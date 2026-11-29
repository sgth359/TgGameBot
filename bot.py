import asyncio
import functools
import html
import io
import json
import logging
import os
import random
import re
import time
import urllib.parse
from collections import deque
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

import turso_serverless
from contextlib import asynccontextmanager
import httpx
from aiohttp import web
from telegram import ChatPermissions, ForceReply, InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.constants import ChatMemberStatus, ChatType, ParseMode
from telegram.error import BadRequest
from telegram.ext import (
    Application,
    ApplicationHandlerStop,
    CallbackQueryHandler,
    ChatMemberHandler,
    ChatJoinRequestHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters,
)

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s")
log = logging.getLogger("games-bot")

TOKEN = os.environ["BOT_TOKEN"]
PORT = int(os.environ.get("PORT", "10000"))
SELF_URL = os.environ.get("RENDER_EXTERNAL_URL") or os.environ.get("SELF_URL")
DATABASE_URL = os.environ.get("DATABASE_URL") or os.environ.get("TURSO_DATABASE_URL")
TURSO_AUTH_TOKEN = (os.environ.get("TURSO_AUTH_TOKEN") or os.environ.get("TURSO_TOKEN") or os.environ.get("DATABASE_AUTH_TOKEN"))
DATA_FILE = os.environ.get("DATA_FILE", "data.json")  # запасной вариант без базы
ADMIN_IDS = {int(x) for x in os.environ.get("ADMIN_IDS", "").split(",") if x.strip().isdigit()}

BINGO_MIN, BINGO_MAX, BINGO_COUNT = 1, 100, 5
MAX_STRIKES = 3
PING_INTERVAL = 600  # секунд
TRIGGER_COOLDOWN = float(os.environ.get("TRIGGER_COOLDOWN", "10"))  # пауза между срабатываниями одного триггера в чате, сек

WARN_LIMIT = int(os.environ.get("WARN_LIMIT", "3"))  # предупреждений до автомута (по умолчанию; меняется в /settings)
WARN_MUTE_HOURS = int(os.environ.get("WARN_MUTE_HOURS", "24"))  # длительность автомута, часы (по умолчанию)
DEFAULT_MUTE_SECONDS = int(os.environ.get("DEFAULT_MUTE_MINUTES", "60")) * 60  # /mute без времени
DEFAULT_TZ = os.environ.get("DEFAULT_TZ", "Europe/Moscow")  # часовой пояс ночного режима по умолчанию
NOTICE_SECONDS = 15  # через сколько секунд удаляются предупреждения бота

# ---------------------------------------------------------------- состояние

# разрешённые чаты: chat_id -> название (кэш, источник правды — база)
allowed_chats: dict[int, str] = {}
# постоянные топы (/top): ключ игрока -> подпись
perm_tops: dict[str, str] = {}
# должники: номер долга -> {"key", "label", "title"}
debts: dict[int, dict] = {}
# чёрный список: ключ игрока -> {"label", "reason"}
blacklist: dict[str, dict] = {}
# триггеры: номер -> {"phrase", "kind", "file_id", "text", "src_chat", "src_msg"}
triggers: dict[int, dict] = {}
trigger_last: dict[tuple[int, int], float] = {}
# триггеры, ожидающие выбора «от лица бота / пересланное»: номер -> данные
pending_triggers: dict[int, dict] = {}
trigger_seq = 0
# --- защитник
# кому разрешены ссылки: chat_id -> {ключ игрока: подпись}
link_allow: dict[int, dict[str, str]] = {}
# стоп-слова: chat_id -> [слова в нижнем регистре]
stopwords: dict[int, list[str]] = {}
# настройки чата (меняются в /settings): chat_id -> {имя: значение}
chat_settings: dict[int, dict] = {}
DEFAULT_SETTINGS = {
    "antilink": True,
    "night": False,
    "night_start": "00:00",
    "night_end": "08:00",
    "tz": DEFAULT_TZ,
    "night_locked": False,  # чат сейчас закрыт ночным режимом
    "night_perms": None,  # права чата до закрытия (чтобы вернуть как было)
    "warn_limit": WARN_LIMIT,
    "warn_mute_h": WARN_MUTE_HOURS,
    "nickwatch": True,  # сообщать в чат о смене ника
    "welcome_on": False,
    "welcome_text": "Добро пожаловать, {имя}!",
    "welcome_del": 0,  # через сколько секунд удалять приветствие (0 — не удалять)
    "bye_on": False,
    "bye_text": "{имя} покинул чат.",
    "welcome_media": None, "welcome_buttons": [],  # медиа и URL-кнопки приветствия
    "bye_media": None, "bye_buttons": [],
    "welcome_below": False, "bye_below": False, "rm_below": False,  # медиа под текстом (подпись над медиа)
    "welcome_thread": None, "bye_thread": None, "rm_thread": None,  # тема форума для публикации
    "rm_on": False, "rm_text": "", "rm_media": None, "rm_buttons": [],  # повторяющееся сообщение
    "rm_every": 360, "rm_del": True, "rm_last": 0, "rm_last_msg": None,
    "rules_text": "",
    "captcha": False,
    "captcha_min": 3,
    "media_block": [],  # запрещённые типы сообщений
    "alpha_block": [],  # запрещённые алфавиты
    "maxlen": 0,  # максимальная длина сообщения (0 — без ограничений)
    "repeat": 0,  # сколько одинаковых сообщений подряд считать повтором (0 — выкл)
    "log_chat": None,  # куда писать журнал событий
    "call_admin": False,
    "join_mode": False,
    "del_service": False,
    "bot_guard": False,
    "no_channels": False,
    "antispam": False,  # массовые упоминания, много ссылок или хэштегов в одном сообщении
}
# предупреждения: (chat_id, user_id) -> количество
warns: dict[tuple[int, int], int] = {}
# username (в нижнем регистре) -> user_id: нужно, чтобы работали /ban @юзер и т. п.
seen_users: dict[str, int] = {}
# как человека зовут сейчас и раньше: user_id -> {"username", "name", "hist": [строки]}
known_names: dict[int, dict] = {}
# группы, где бот состоит (чтобы подключать их кнопкой в личке): chat_id -> название
known_chats: dict[int, str] = {}
# смена ника, о которой ещё не сообщили в некоторых чатах: user_id -> {"old", "new", "chats"}
name_pending: dict[int, dict] = {}
# капча: (chat_id, user_id) -> {"msg_id", "task", "thread", "name"}
captcha_pending: dict[tuple[int, int], dict] = {}
silent_left: set = set()  # исключённые ботом: прощание о них не пишем
call_last: dict[int, float] = {}
repeat_log: dict[tuple[int, int], deque] = {}
# постоянные топы по ID: user_id -> ключ в perm_tops
perm_top_uids: dict[int, str] = {}
admin_cache: dict[tuple[int, int], tuple[float, bool]] = {}
# ждём ответ от админа в личке (своё время ночи, часовой пояс, новое стоп-слово)
dm_input: dict[int, dict] = {}
night_retry_at: dict[int, float] = {}
_bg_tasks: set = set()
# chat_id -> состояние игры
games: dict[int, dict] = {}
# (chat_id, user_id): человек нажал «Записаться» и сейчас должен прислать числа в чат
pending: set[tuple[int, int]] = set()

# --- подкрутка (только админы бота): chat_id -> deque чисел
rig_roulette: dict[int, deque] = {}   # числа для рулетки, по одному на /random
rig_bingo: dict[int, deque] = {}      # числа для бинго, «вплавляются» в строки /line


# ---------------------------------------------------------------- хранилище (Turso / LibSQL)

pool = None


class _Transaction:
    """Транзакция поверх DB-API соединения Turso Serverless."""
    def __init__(self, connection):
        self.connection = connection

    async def __aenter__(self):
        await self.connection._lock.acquire()
        self.connection._tx_owner = asyncio.current_task()
        try:
            await self.connection._run(self.connection._execute_sync, "BEGIN", ())
        except Exception:
            self.connection._tx_owner = None
            self.connection._lock.release()
            raise
        return self.connection

    async def __aexit__(self, exc_type, exc, tb):
        try:
            await self.connection._run(
                self.connection._execute_sync,
                "COMMIT" if exc_type is None else "ROLLBACK",
                (),
            )
        finally:
            self.connection._tx_owner = None
            self.connection._lock.release()
        return False


class LibSQLConnection:
    """Async-адаптер над официальным HTTP-драйвером turso_serverless."""
    def __init__(self, raw):
        self.raw = raw
        self._lock = asyncio.Lock()
        self._in_transaction = False
        self._tx_owner = None

    @staticmethod
    def _sql(query: str) -> str:
        # SQLite/libSQL понимает нумерованные ?1, ?2.
        return re.sub(r"\$(\d+)", r"?\1", query)

    async def _run(self, func, *args):
        # Соединение общее для обработчиков; сериализуем обращения к нему.
        # Владелец транзакции уже держит lock и может выполнять запросы внутри неё.
        if self._tx_owner is asyncio.current_task():
            return await asyncio.to_thread(func, *args)
        async with self._lock:
            return await asyncio.to_thread(func, *args)

    @staticmethod
    def _cursor_rows(cursor):
        rows = cursor.fetchall()
        description = cursor.description or []
        names = [col[0] for col in description]
        out = []
        for row in rows:
            if isinstance(row, dict):
                out.append(dict(row))
            elif hasattr(row, "keys"):
                out.append({key: row[key] for key in row.keys()})
            else:
                out.append(dict(zip(names, row)))
        return out

    def _execute_sync(self, sql, params):
        cursor = self.raw.execute(sql, params)
        command = sql.lstrip().split(None, 1)[0].upper() if sql.strip() else ""
        if command == "BEGIN":
            self._in_transaction = True
        elif command in ("COMMIT", "END", "ROLLBACK"):
            self._in_transaction = False
        elif not self._in_transaction:
            # Старый async-драйвер фиксировал каждый запрос отдельно.
            # Сохраняем такое же поведение для обычных обработчиков бота.
            self.raw.commit()
        return cursor

    async def execute(self, query: str, *args):
        params = tuple(args) if args else ()
        return await self._run(self._execute_sync, self._sql(query), params)

    def _fetch_sync(self, sql, params):
        cursor = self.raw.execute(sql, params)
        rows = self._cursor_rows(cursor)
        if not self._in_transaction:
            self.raw.commit()
        return rows

    async def fetch(self, query: str, *args):
        params = tuple(args) if args else ()
        return await self._run(self._fetch_sync, self._sql(query), params)

    async def fetchrow(self, query: str, *args):
        rows = await self.fetch(query, *args)
        return rows[0] if rows else None

    async def executemany(self, query: str, records):
        sql = self._sql(query)
        rows = [tuple(values) for values in records]
        if not rows:
            return None
        def run_many():
            cursor = self.raw.executemany(sql, rows)
            if not self._in_transaction:
                self.raw.commit()
            return cursor
        return await self._run(run_many)

    def transaction(self):
        return _Transaction(self)


class LibSQLPool:
    def __init__(self, raw):
        self.raw = raw
        self.connection = LibSQLConnection(raw)

    @asynccontextmanager
    async def acquire(self):
        yield self.connection

    async def execute(self, query: str, *args):
        return await self.connection.execute(query, *args)

    async def fetch(self, query: str, *args):
        return await self.connection.fetch(query, *args)

    async def fetchrow(self, query: str, *args):
        return await self.connection.fetchrow(query, *args)

    async def close(self):
        close = getattr(self.raw, "close", None)
        if close:
            await self.connection._run(close)


def _libsql_url(url: str) -> str:
    url = url.strip()
    # turso_serverless работает по HTTP; официальный URL Turso libsql://
    # принимается драйвером напрямую и не требует WebSocket.
    if url.startswith(("libsql://", "https://")):
        return url
    raise ValueError("DATABASE_URL должен начинаться с libsql:// или https://")


async def _ensure_column(c, table: str, column: str, declaration: str):
    rows = await c.fetch(f"PRAGMA table_info({table})")
    if column not in {r["name"] for r in rows}:
        await c.execute(f"ALTER TABLE {table} ADD COLUMN {column} {declaration}")


async def _ensure_trigger_schema(c):
    # В старой PostgreSQL-схеме phrase был UNIQUE глобально. В новой версии
    # уникальность должна быть парой (chat_id, phrase), поэтому при необходимости
    # пересоздаём таблицу, предварительно копируя все строки.
    indexes = await c.fetch("PRAGMA index_list(triggers)")
    global_phrase_unique = False
    for idx in indexes:
        if idx.get("unique"):
            cols = await c.fetch(f"PRAGMA index_info('{idx['name']}')")
            if [x["name"] for x in cols] == ["phrase"]:
                global_phrase_unique = True
                break
    if global_phrase_unique:
        await c.execute("""CREATE TABLE triggers_new (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            phrase TEXT NOT NULL, kind TEXT NOT NULL, file_id TEXT, content TEXT,
            src_chat INTEGER, src_msg INTEGER, chat_id INTEGER
        )""")
        old_cols = {r["name"] for r in await c.fetch("PRAGMA table_info(triggers)")}
        fields = ["id", "phrase", "kind", "file_id", "content"]
        for optional in ("src_chat", "src_msg", "chat_id"):
            if optional in old_cols:
                fields.append(optional)
        select_fields = fields + [x for x in ("src_chat", "src_msg", "chat_id") if x not in fields]
        expressions = [x if x in fields else "NULL AS " + x for x in select_fields]
        await c.execute(
            "INSERT INTO triggers_new (" + ",".join(select_fields) + ") SELECT " + ",".join(expressions) + " FROM triggers"
        )
        await c.execute("DROP TABLE triggers")
        await c.execute("ALTER TABLE triggers_new RENAME TO triggers")
    await _ensure_column(c, "triggers", "src_chat", "INTEGER")
    await _ensure_column(c, "triggers", "src_msg", "INTEGER")
    await _ensure_column(c, "triggers", "chat_id", "INTEGER")
    await c.execute("CREATE UNIQUE INDEX IF NOT EXISTS triggers_chat_phrase ON triggers (chat_id, phrase)")



def load_file():
    try:
        with open(DATA_FILE, encoding="utf-8") as f:
            d = json.load(f)
        allowed_chats.update({int(k): v for k, v in d.get("chats", {}).items()})
        perm_tops.update(d.get("tops", {}))
        for k, v in d.get("top_uids", {}).items():
            perm_top_uids[int(k)] = v
        debts.update({int(k): v for k, v in d.get("debts", {}).items()})
        blacklist.update(d.get("black", {}))
        for k, v in d.get("triggers", {}).items():
            triggers[int(k)] = make_trigger(
                v["phrase"], v["kind"], v.get("file_id"), v.get("text"), v.get("src_chat"), v.get("src_msg"),
                v.get("chat_id"),
            )
        for c, m in d.get("link_allow", {}).items():
            link_allow[int(c)] = dict(m)
        for c, w in d.get("stopwords", {}).items():
            stopwords[int(c)] = list(w)
        for c, st in d.get("chat_settings", {}).items():
            chat_settings[int(c)] = dict(st)
        for k, n in d.get("warns", {}).items():
            c, u = k.split(":")
            warns[(int(c), int(u))] = n
        for k, v in d.get("names", {}).items():
            known_names[int(k)] = v
        for k, v in d.get("known_chats", {}).items():
            known_chats[int(k)] = v
    except FileNotFoundError:
        pass
    except Exception as e:
        log.warning("не удалось прочитать %s: %s", DATA_FILE, e)


def save_file():
    try:
        with open(DATA_FILE, "w", encoding="utf-8") as f:
            json.dump(
                {
                    "chats": {str(k): v for k, v in allowed_chats.items()},
                    "tops": perm_tops,
                    "top_uids": {str(k): v for k, v in perm_top_uids.items()},
                    "debts": {str(k): v for k, v in debts.items()},
                    "black": blacklist,
                    "triggers": {
                        str(k): dict(t) for k, t in triggers.items()
                    },
                    "link_allow": {str(c): m for c, m in link_allow.items()},
                    "stopwords": {str(c): w for c, w in stopwords.items()},
                    "chat_settings": {str(c): st for c, st in chat_settings.items()},
                    "warns": {f"{c}:{u}": n for (c, u), n in warns.items()},
                    "names": {str(k): v for k, v in known_names.items()},
                    "known_chats": {str(k): v for k, v in known_chats.items()},
                },
                f,
                ensure_ascii=False,
            )
    except Exception as e:
        log.warning("не удалось сохранить %s: %s", DATA_FILE, e)


async def init_storage():
    global pool
    if DATABASE_URL:
        if not TURSO_AUTH_TOKEN:
            raise RuntimeError("Не задан TURSO_AUTH_TOKEN (или TURSO_TOKEN)")
        raw = turso_serverless.connect(_libsql_url(DATABASE_URL), auth_token=TURSO_AUTH_TOKEN)
        pool = LibSQLPool(raw)
        async with pool.acquire() as c:
            schema = [
                "CREATE TABLE IF NOT EXISTS chats (chat_id INTEGER PRIMARY KEY, title TEXT NOT NULL DEFAULT '')",
                "CREATE TABLE IF NOT EXISTS tops (user_key TEXT PRIMARY KEY, label TEXT NOT NULL DEFAULT '')",
                "CREATE TABLE IF NOT EXISTS debts (id INTEGER PRIMARY KEY AUTOINCREMENT, user_key TEXT NOT NULL, label TEXT NOT NULL DEFAULT '', title TEXT NOT NULL, created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP)",
                "CREATE TABLE IF NOT EXISTS blacklist (user_key TEXT PRIMARY KEY, label TEXT NOT NULL DEFAULT '', reason TEXT NOT NULL DEFAULT '')",
                "CREATE TABLE IF NOT EXISTS triggers (id INTEGER PRIMARY KEY AUTOINCREMENT, phrase TEXT NOT NULL, kind TEXT NOT NULL, file_id TEXT, content TEXT, src_chat INTEGER, src_msg INTEGER, chat_id INTEGER)",
                "CREATE TABLE IF NOT EXISTS link_allow (chat_id INTEGER NOT NULL, user_key TEXT NOT NULL, label TEXT NOT NULL DEFAULT '', PRIMARY KEY (chat_id, user_key))",
                "CREATE TABLE IF NOT EXISTS stopwords (chat_id INTEGER NOT NULL, word TEXT NOT NULL, PRIMARY KEY (chat_id, word))",
                "CREATE TABLE IF NOT EXISTS chat_cfg (chat_id INTEGER PRIMARY KEY, data TEXT NOT NULL)",
                "CREATE TABLE IF NOT EXISTS warns (chat_id INTEGER NOT NULL, user_id INTEGER NOT NULL, cnt INTEGER NOT NULL, PRIMARY KEY (chat_id, user_id))",
                "CREATE TABLE IF NOT EXISTS seen_users (username TEXT PRIMARY KEY, user_id INTEGER NOT NULL)",
                "CREATE TABLE IF NOT EXISTS user_names (user_id INTEGER PRIMARY KEY, username TEXT, name TEXT NOT NULL DEFAULT '', hist TEXT NOT NULL DEFAULT '[]')",
                "CREATE TABLE IF NOT EXISTS known_chats (chat_id INTEGER PRIMARY KEY, title TEXT NOT NULL DEFAULT '')",
            ]
            for statement in schema:
                await c.execute(statement)
            await _ensure_column(c, "tops", "user_id", "INTEGER")
            await _ensure_column(c, "debts", "user_id", "INTEGER")
            await _ensure_column(c, "blacklist", "user_id", "INTEGER")
            await _ensure_trigger_schema(c)
            for r in await c.fetch("SELECT chat_id, title FROM chats"):
                allowed_chats[r["chat_id"]] = r["title"]
            for r in await c.fetch("SELECT user_key, label, user_id FROM tops"):
                perm_tops[r["user_key"]] = r["label"]
                if r["user_id"]:
                    perm_top_uids[r["user_id"]] = r["user_key"]
            for r in await c.fetch("SELECT id, user_key, label, title, user_id FROM debts ORDER BY id"):
                debts[r["id"]] = {"key": r["user_key"], "label": r["label"], "title": r["title"], "uid": r["user_id"]}
            for r in await c.fetch("SELECT user_key, label, reason, user_id FROM blacklist"):
                blacklist[r["user_key"]] = {"label": r["label"], "reason": r["reason"], "uid": r["user_id"]}
            for r in await c.fetch("SELECT id, phrase, kind, file_id, content, src_chat, src_msg, chat_id FROM triggers ORDER BY id"):
                triggers[r["id"]] = make_trigger(r["phrase"], r["kind"], r["file_id"], r["content"], r["src_chat"], r["src_msg"], r["chat_id"])
            for r in await c.fetch("SELECT chat_id, user_key, label FROM link_allow"):
                link_allow.setdefault(r["chat_id"], {})[r["user_key"]] = r["label"]
            for r in await c.fetch("SELECT chat_id, word FROM stopwords"):
                stopwords.setdefault(r["chat_id"], []).append(r["word"])
            try:
                for r in await c.fetch("SELECT chat_id, antilink FROM chat_settings"):
                    chat_settings.setdefault(r["chat_id"], {})["antilink"] = r["antilink"]
            except Exception:
                pass
            for r in await c.fetch("SELECT chat_id, data FROM chat_cfg"):
                chat_settings.setdefault(r["chat_id"], {}).update(json.loads(r["data"]))
            for r in await c.fetch("SELECT chat_id, user_id, cnt FROM warns"):
                warns[(r["chat_id"], r["user_id"])] = r["cnt"]
            for r in await c.fetch("SELECT username, user_id FROM seen_users"):
                seen_users[r["username"]] = r["user_id"]
            for r in await c.fetch("SELECT chat_id, title FROM known_chats"):
                known_chats[r["chat_id"]] = r["title"]
            for r in await c.fetch("SELECT user_id, username, name, hist FROM user_names"):
                known_names[r["user_id"]] = {"username": r["username"], "name": r["name"], "hist": json.loads(r["hist"])}
        log.info("Turso LibSQL подключена: чатов %d, топов %d, долгов %d, в черном списке %d", len(allowed_chats), len(perm_tops), len(debts), len(blacklist))
    else:
        log.warning("DATABASE_URL не задан — данные хранятся в файле %s и могут пропасть при деплое", DATA_FILE)
        load_file()
    for x in os.environ.get("ALLOWED_CHATS", "").split(","):
        x = x.strip()
        if re.fullmatch(r"-?\d+", x):
            allowed_chats.setdefault(int(x), "?")
    await migrate_legacy_triggers()


last_db_error = ""  # текст последней ошибки базы: его показываем админу вместе с «не удалось сохранить»


def db_fail_text(prefix: str = "Не удалось сохранить в базу") -> str:
    return prefix + (f": {last_db_error[:140]}" if last_db_error else ".")


async def db_exec(query: str, *args) -> bool:
    """Выполнить запись в базу (с повторами при временной недоступности Turso)."""
    global last_db_error
    if pool is None:
        save_file()
        return True
    for _ in range(3):
        try:
            await pool.execute(query, *args)
            return True
        except (OSError, TimeoutError, ConnectionError) as e:
            last_db_error = f"{type(e).__name__}: {e}"
            log.warning("база недоступна, повтор: %s", e)
            await asyncio.sleep(2.0)
        except Exception as e:
            last_db_error = f"{type(e).__name__}: {e}"
            log.error("ошибка записи в базу: %s", e)
            return False
    return False


async def storage_add_chat(chat_id: int, title: str) -> bool:
    allowed_chats[chat_id] = title
    return await db_exec(
        "INSERT INTO chats (chat_id, title) VALUES ($1, $2) "
        "ON CONFLICT (chat_id) DO UPDATE SET title = EXCLUDED.title",
        chat_id,
        title,
    )


async def storage_del_chat(chat_id: int) -> bool:
    allowed_chats.pop(chat_id, None)
    return await db_exec("DELETE FROM chats WHERE chat_id = $1", chat_id)


async def storage_add_top(key: str, label: str, uid=None) -> bool:
    perm_tops[key] = label
    if uid:
        perm_top_uids[uid] = key
    return await db_exec(
        "INSERT INTO tops (user_key, label, user_id) VALUES ($1, $2, $3) "
        "ON CONFLICT (user_key) DO UPDATE SET label = EXCLUDED.label, user_id = EXCLUDED.user_id",
        key,
        label,
        uid,
    )


async def storage_del_top(key: str) -> bool:
    perm_tops.pop(key, None)
    for uid in [u for u, k in perm_top_uids.items() if k == key]:
        del perm_top_uids[uid]
    return await db_exec("DELETE FROM tops WHERE user_key = $1", key)


async def db_fetchrow(query: str, *args):
    """Запись с возвратом строки (INSERT ... RETURNING), с повторами. None — не вышло."""
    global last_db_error
    for _ in range(3):
        try:
            return await pool.fetchrow(query, *args)
        except (OSError, TimeoutError, ConnectionError) as e:
            last_db_error = f"{type(e).__name__}: {e}"
            log.warning("база недоступна, повтор: %s", e)
            await asyncio.sleep(2.0)
        except Exception as e:
            last_db_error = f"{type(e).__name__}: {e}"
            log.error("ошибка записи в базу: %s", e)
            return None
    return None


async def storage_add_debt(key: str, label: str, title: str, uid=None):
    """Возвращает номер долга или None, если сохранить не удалось."""
    if pool is None:
        new_id = max(debts, default=0) + 1
        debts[new_id] = {"key": key, "label": label, "title": title, "uid": uid}
        save_file()
        return new_id
    row = await db_fetchrow(
        "INSERT INTO debts (user_key, label, title, user_id) VALUES ($1, $2, $3, $4) RETURNING id",
        key,
        label,
        title,
        uid,
    )
    if row is None:
        return None
    debts[row["id"]] = {"key": key, "label": label, "title": title, "uid": uid}
    return row["id"]


async def storage_del_debt(debt_id: int) -> bool:
    debts.pop(debt_id, None)
    return await db_exec("DELETE FROM debts WHERE id = $1", debt_id)


async def storage_add_black(key: str, label: str, reason: str, uid=None) -> bool:
    old_uid = blacklist.get(key, {}).get("uid")
    uid = uid or old_uid
    blacklist[key] = {"label": label, "reason": reason, "uid": uid}
    return await db_exec(
        "INSERT INTO blacklist (user_key, label, reason, user_id) VALUES ($1, $2, $3, $4) "
        "ON CONFLICT (user_key) DO UPDATE SET label = EXCLUDED.label, reason = EXCLUDED.reason, "
        "user_id = EXCLUDED.user_id",
        key,
        label,
        reason,
        uid,
    )


async def storage_del_black(key: str) -> bool:
    blacklist.pop(key, None)
    return await db_exec("DELETE FROM blacklist WHERE user_key = $1", key)


def make_trigger(phrase: str, kind: str, file_id, text, src_chat=None, src_msg=None, chat_id=None) -> dict:
    return {
        "phrase": phrase,
        "kind": kind,
        "file_id": file_id,
        "text": text,
        "src_chat": src_chat,  # откуда пересылать (режим «пересланное»)
        "src_msg": src_msg,
        "chat_id": chat_id,  # чат, которому принадлежит триггер (у каждого чата свои)
    }


async def storage_set_trigger(phrase: str, kind: str, file_id, text, src_chat=None, src_msg=None, chat_id=None):
    """Создаёт триггер чата или заменяет существующий с той же фразой в этом чате. Возвращает номер или None."""
    phrase = phrase.lower()
    existing = next(
        (i for i, t in triggers.items() if t["phrase"] == phrase and t.get("chat_id") == chat_id), None
    )
    if pool is None:
        tid = existing or max(triggers, default=0) + 1
    elif existing:
        ok = await db_exec(
            "UPDATE triggers SET kind = $2, file_id = $3, content = $4, src_chat = $5, src_msg = $6 "
            "WHERE id = $1",
            existing,
            kind,
            file_id,
            text,
            src_chat,
            src_msg,
        )
        if not ok:
            return None
        tid = existing
    else:
        row = await db_fetchrow(
            "INSERT INTO triggers (phrase, kind, file_id, content, src_chat, src_msg, chat_id) "
            "VALUES ($1, $2, $3, $4, $5, $6, $7) "
            "ON CONFLICT (chat_id, phrase) DO UPDATE SET kind = EXCLUDED.kind, file_id = EXCLUDED.file_id, "
            "content = EXCLUDED.content, src_chat = EXCLUDED.src_chat, src_msg = EXCLUDED.src_msg "
            "RETURNING id",
            phrase,
            kind,
            file_id,
            text,
            src_chat,
            src_msg,
            chat_id,
        )
        if row is None:
            return None
        tid = row["id"]
    triggers[tid] = make_trigger(phrase, kind, file_id, text, src_chat, src_msg, chat_id)
    if pool is None:
        save_file()
    return tid


async def migrate_legacy_triggers():
    """Раньше триггеры были общими на все чаты. Теперь у каждого чата свои: старые копируем в каждый чат из списка."""
    legacy = [t for t in triggers.values() if t.get("chat_id") is None]
    if not legacy or not allowed_chats:
        return
    for i in [i for i, t in triggers.items() if t.get("chat_id") is None]:
        await storage_del_trigger(i)
    for chat_id in list(allowed_chats):
        for t in legacy:
            await storage_set_trigger(
                t["phrase"], t["kind"], t["file_id"], t["text"], t.get("src_chat"), t.get("src_msg"), chat_id
            )
    log.info("общие триггеры (%d) скопированы в каждый чат (%d)", len(legacy), len(allowed_chats))


async def storage_del_trigger(trigger_id: int) -> bool:
    t = triggers.pop(trigger_id, None)
    if t is not None and t.get("chat_id") is not None:
        return await db_exec(
            "DELETE FROM triggers WHERE id = $1 OR (chat_id = $2 AND phrase = $3)",
            trigger_id, t["chat_id"], t["phrase"],
        )
    return await db_exec("DELETE FROM triggers WHERE id = $1", trigger_id)


def spawn(coro):
    """Фоновая задача (чтобы не ждать запись в базу)."""
    task = asyncio.create_task(coro)
    _bg_tasks.add(task)
    task.add_done_callback(_bg_tasks.discard)


def setting(chat_id: int, name: str):
    return chat_settings.get(chat_id, {}).get(name, DEFAULT_SETTINGS[name])


async def storage_allow_link(chat_id: int, keys: list, label: str) -> bool:
    ok = True
    for k in keys:
        link_allow.setdefault(chat_id, {})[k] = label
        ok = await db_exec(
            "INSERT INTO link_allow (chat_id, user_key, label) VALUES ($1, $2, $3) "
            "ON CONFLICT (chat_id, user_key) DO UPDATE SET label = EXCLUDED.label",
            chat_id,
            k,
            label,
        ) and ok
    return ok


async def storage_deny_link(chat_id: int, keys: list) -> bool:
    ok = True
    for k in keys:
        link_allow.get(chat_id, {}).pop(k, None)
        ok = await db_exec(
            "DELETE FROM link_allow WHERE chat_id = $1 AND user_key = $2", chat_id, k
        ) and ok
    return ok


async def storage_add_word(chat_id: int, word: str) -> bool:
    words = stopwords.setdefault(chat_id, [])
    if word not in words:
        words.append(word)
    return await db_exec(
        "INSERT INTO stopwords (chat_id, word) VALUES ($1, $2) ON CONFLICT DO NOTHING", chat_id, word
    )


async def storage_del_word(chat_id: int, word: str) -> bool:
    if word in stopwords.get(chat_id, []):
        stopwords[chat_id].remove(word)
    return await db_exec("DELETE FROM stopwords WHERE chat_id = $1 AND word = $2", chat_id, word)


async def storage_save_cfg(chat_id: int) -> bool:
    """Все настройки чата одной JSON-строкой."""
    data = json.dumps(chat_settings.get(chat_id, {}), ensure_ascii=False)
    return await db_exec(
        "INSERT INTO chat_cfg (chat_id, data) VALUES ($1, $2) "
        "ON CONFLICT (chat_id) DO UPDATE SET data = EXCLUDED.data",
        chat_id,
        data,
    )


async def storage_set_setting(chat_id: int, name: str, value) -> bool:
    chat_settings.setdefault(chat_id, {})[name] = value
    return await storage_save_cfg(chat_id)


async def storage_set_warns(chat_id: int, user_id: int, n: int) -> bool:
    if n <= 0:
        warns.pop((chat_id, user_id), None)
        return await db_exec("DELETE FROM warns WHERE chat_id = $1 AND user_id = $2", chat_id, user_id)
    warns[(chat_id, user_id)] = n
    return await db_exec(
        "INSERT INTO warns (chat_id, user_id, cnt) VALUES ($1, $2, $3) "
        "ON CONFLICT (chat_id, user_id) DO UPDATE SET cnt = EXCLUDED.cnt",
        chat_id,
        user_id,
        n,
    )


async def storage_seen(username: str, user_id: int):
    seen_users[username] = user_id
    if pool is not None:  # в базу пишем в фоне и только при изменении
        spawn(
            db_exec(
                "INSERT INTO seen_users (username, user_id) VALUES ($1, $2) "
                "ON CONFLICT (username) DO UPDATE SET user_id = EXCLUDED.user_id",
                username,
                user_id,
            )
        )


# ---------------------------------------------------------------- helpers

def user_key_label(user):
    """Ключ для сравнения и подпись для списка."""
    if user.username:
        return "@" + user.username.lower(), "@" + user.username
    name = html.escape(user.full_name)
    return f"id:{user.id}", f'<a href="tg://user?id={user.id}">{name}</a>'


def is_num(token: str) -> bool:
    return token.isascii() and token.isdigit()


def is_top(game, key: str) -> bool:
    """Топ: постоянный (/top, находим и по ID после смены ника) или на эту игру (/vtop)."""
    if key in perm_tops or key in game["vtops"]:
        return True
    uid = key_uid(key)
    return bool(uid and uid in perm_top_uids)


def fmt_user(username) -> str:
    return f"@{username}" if username else "нет"


async def storage_save_name(uid: int) -> bool:
    rec = known_names[uid]
    return await db_exec(
        "INSERT INTO user_names (user_id, username, name, hist) VALUES ($1, $2, $3, $4) "
        "ON CONFLICT (user_id) DO UPDATE SET username = EXCLUDED.username, name = EXCLUDED.name, "
        "hist = EXCLUDED.hist",
        uid,
        rec["username"],
        rec["name"],
        json.dumps(rec["hist"], ensure_ascii=False),
    )


def name_change_text(uid: int, old: dict, new_u, new_n: str) -> str:
    lines = [
        "🔄 <b>Смена ника</b>",
        f'👤 <a href="tg://user?id={uid}">{html.escape(new_n)}</a> (ID <code>{uid}</code>)',
    ]
    if old["username"] != new_u:
        lines.append(f"Юзернейм: {fmt_user(old['username'])} → {fmt_user(new_u)}")
    if old["name"] != new_n:
        lines.append(f"Имя: {html.escape(old['name'])} → {html.escape(new_n)}")
    return "\n".join(lines)


async def check_name_change(bot, chat_id: int, user, thread=None):
    """Замечает смену юзернейма/имени и сообщает об этом в чат (в каждом чате, где человек пишет)."""
    cur_u, cur_n = user.username, user.full_name
    rec = known_names.get(user.id)
    if rec is None:  # видим человека впервые — просто запоминаем
        known_names[user.id] = {"username": cur_u, "name": cur_n, "hist": []}
        await storage_save_name(user.id)
        return
    if rec["username"] != cur_u or rec["name"] != cur_n:
        old = {"username": rec["username"], "name": rec["name"]}
        today = datetime.now(get_tz(DEFAULT_TZ) or timezone.utc).strftime("%d.%m.%Y")
        rec["hist"] = ([f"{today}: {fmt_user(old['username'])} · {old['name']}"] + rec["hist"])[:10]
        rec["username"], rec["name"] = cur_u, cur_n
        await storage_save_name(user.id)
        # сообщить нужно в каждом чате, где этот человек потом напишет
        name_pending[user.id] = {"old": old, "new": (cur_u, cur_n), "chats": set(allowed_chats)}
    p = name_pending.get(user.id)
    if p and chat_id in p["chats"]:
        p["chats"].discard(chat_id)
        if not p["chats"]:
            name_pending.pop(user.id, None)
        if setting(chat_id, "nickwatch"):
            try:
                await bot.send_message(
                    chat_id,
                    name_change_text(user.id, p["old"], *p["new"]),
                    parse_mode=ParseMode.HTML,
                    message_thread_id=thread,
                )
            except Exception as e:
                log.warning("не удалось сообщить о смене ника: %s", e)


def key_uid(key: str):
    """ID человека по ключу: «id:123» или «@ник» (если бот уже видел этого человека)."""
    if key.startswith("id:"):
        return int(key[3:])
    return seen_users.get(key[1:])


def self_uid(user, key: str):
    """ID пишущего, если ключ — его собственный (а не чужой «@юзер» из команды)."""
    return user.id if key == user_key_label(user)[0] else None


def find_black(key: str, uid=None):
    """Ищет человека в чёрном списке и по @нику, и по ID — так он не уйдёт от списка сменой ника.
    -> (ключ записи, запись) или (None, None)."""
    if key in blacklist:
        return key, blacklist[key]
    uid = uid or key_uid(key)
    if uid:
        if f"id:{uid}" in blacklist:
            return f"id:{uid}", blacklist[f"id:{uid}"]
        for k, e in blacklist.items():
            if e.get("uid") == uid:
                return k, e
    return None, None


def black_entry(key: str, uid=None):
    return find_black(key, uid)[1]


def debt_mark(key: str) -> str:
    """Пометка в конце записи: должник (находим и по @нику, и по ID)."""
    uid = key_uid(key)
    titles = [
        html.escape(d["title"])
        for d in debts.values()
        if d["key"] == key or (uid and d.get("uid") == uid)
    ]
    return f" 💸 должен {', '.join(titles)}" if titles else ""


async def sync_identity(user):
    """Привязывает долги и чёрный список к ID человека и обновляет его текущий ник в подписях."""
    if not debts and not blacklist and not perm_tops:
        return
    key, label = user_key_label(user)
    top_key = perm_top_uids.get(user.id)
    if top_key and top_key in perm_tops:
        if perm_tops[top_key] != label:
            perm_tops[top_key] = label
            spawn(db_exec("UPDATE tops SET label = $2 WHERE user_key = $1", top_key, label))
    elif key in perm_tops:  # топ добавлен по нику — привязываем к ID
        perm_top_uids[user.id] = key
        perm_tops[key] = label
        spawn(db_exec("UPDATE tops SET user_id = $2, label = $3 WHERE user_key = $1", key, user.id, label))
    for did, d in debts.items():
        if d.get("uid") == user.id or (d.get("uid") is None and d["key"] == key):
            if d.get("uid") != user.id or d["label"] != label:
                d["uid"], d["label"] = user.id, label
                spawn(db_exec("UPDATE debts SET user_id = $2, label = $3 WHERE id = $1", did, user.id, label))
    for k, e in blacklist.items():
        if e.get("uid") == user.id or (e.get("uid") is None and k == key):
            if e.get("uid") != user.id or e["label"] != label:
                e["uid"], e["label"] = user.id, label
                spawn(db_exec("UPDATE blacklist SET user_id = $2, label = $3 WHERE user_key = $1", k, user.id, label))


async def track_user(user):
    """Запоминаем ник -> ID и привязываем человека к долгам и чёрному списку."""
    if user.username:
        low = user.username.lower()
        if seen_users.get(low) != user.id:
            await storage_seen(low, user.id)
    await sync_identity(user)


def black_message(label: str, own: bool) -> str:
    if own:
        return "Вы находитесь в черном списке, свяжитесь с администратором чата."
    return f"{label} находится в черном списке, свяжитесь с администратором чата."


def parse_numbers(tokens, top=False):
    allowed = (BINGO_COUNT, BINGO_COUNT + 1) if top else (BINGO_COUNT,)
    if len(tokens) not in allowed or not all(is_num(t) for t in tokens):
        return None
    nums = [int(t) for t in tokens]
    if len(set(nums)) != len(nums):
        return None
    if any(not BINGO_MIN <= n <= BINGO_MAX for n in nums):
        return None
    return nums


def numbers_hint(top=False) -> str:
    if top:
        return f"Нужно {BINGO_COUNT} или {BINGO_COUNT + 1} разных чисел от {BINGO_MIN} до {BINGO_MAX}."
    return f"Нужно ровно {BINGO_COUNT} разных чисел от {BINGO_MIN} до {BINGO_MAX}."


def roulette_add(game, owner: str, label: str):
    """Добавляет запись в рулетку. None — успех, иначе число — лимит записей."""
    limit = 2 if is_top(game, owner) else 1
    n = sum(1 for p in game["players"].values() if p.get("owner") == owner)
    if n >= limit:
        return limit
    game["players"][owner if n == 0 else f"{owner}#{n + 1}"] = {"label": label, "owner": owner}
    return None


def render(game) -> str:
    players = game["players"]
    if game["type"] == "roulette":
        title = "🎰 Рулетка"
        how = "Записаться: напишите @ или @юзер, либо нажмите кнопку."
    else:
        title = f"🎯 Бинго ({BINGO_MIN}–{BINGO_MAX})"
        how = (
            "Записаться тремя способами:\n"
            "• @ 1 2 3 4 5\n"
            "• @юзер 1 2 3 4 5\n"
            "• кнопка ниже, затем 5 чисел ответом на сообщение бота\n"
            "Ответом на любое сообщение бота 5 чисел тоже запишут вас."
        )
    status = "🔒 Список закрыт" if game["closed"] else "🟢 Запись открыта"
    lines = [f"<b>{title}</b>", status, "", f"Участники ({len(players)}):"]
    if not players:
        lines.append("пока никого")
    drawn = game["drawn_set"]
    for i, (k, p) in enumerate(players.items(), 1):
        line = f"{i}. {p['label']}"
        if game["type"] == "bingo":
            nums = " ".join(f"{n}✅" if n in drawn else str(n) for n in p["numbers"])
            line += f" — {nums}"
            if p["strikes"]:
                line += f" ⚠️ {p['strikes']}/{MAX_STRIKES}"
        line += debt_mark(p.get("owner", k))
        lines.append(line)
    if not game["closed"]:
        lines += ["", how]
    return "\n".join(lines)


def keyboard(game):
    if game["closed"]:
        return None
    return InlineKeyboardMarkup([[InlineKeyboardButton("✍️ Записаться", callback_data="join")]])


async def refresh(bot, chat_id, game):
    try:
        await bot.edit_message_text(
            render(game),
            chat_id=chat_id,
            message_id=game["msg_id"],
            parse_mode=ParseMode.HTML,
            reply_markup=keyboard(game),
        )
    except BadRequest as e:
        if "not modified" in str(e).lower():
            return
        log.warning("edit failed, sending new list: %s", e)
        m = await bot.send_message(
            chat_id, render(game), parse_mode=ParseMode.HTML, reply_markup=keyboard(game)
        )
        game["msg_id"] = m.message_id


def render_board(game) -> str:
    """Все выпавшие строки одним списком, по порядку выдачи."""
    drawn = game["drawn"]
    rows = ["; ".join(map(str, drawn[k:k + BINGO_COUNT])) for k in range(0, len(drawn), BINGO_COUNT)]
    header = f"🎯 <b>Выпавшие числа</b> (строк: {len(rows)})\n\n"
    if not rows:
        return header + "пока ничего не выпало"
    sep = "\n➖\n"
    cut = False
    # лимит Telegram — 4096 символов: при переполнении убираем самые старые строки
    while len(header) + len(sep.join(rows)) > 3900 and len(rows) > 1:
        rows.pop(0)
        cut = True
    return header + ("…\n➖\n" if cut else "") + sep.join(rows)


async def update_board(bot, chat_id, game):
    """Общий список выпавших чисел: появляется после /close и обновляется после каждого /line."""
    text = render_board(game)
    mid = game.get("board_msg_id")
    if mid:
        try:
            await bot.edit_message_text(text, chat_id=chat_id, message_id=mid, parse_mode=ParseMode.HTML)
            return
        except BadRequest as e:
            if "not modified" in str(e).lower():
                return
    m = await bot.send_message(chat_id, text, parse_mode=ParseMode.HTML)
    game["board_msg_id"] = m.message_id
    try:  # закрепляем список строк, дальше он только дополняется
        await bot.pin_chat_message(chat_id, m.message_id, disable_notification=True)
    except Exception as e:
        log.warning("не удалось закрепить список строк: %s", e)
        await bot.send_message(
            chat_id,
            "⚠️ Не смог закрепить список строк. Дайте боту право «Закреплять сообщения».",
        )


def is_bot_admin(user) -> bool:
    return user is not None and user.id in ADMIN_IDS


def no_access_text(user) -> str:
    uid = user.id if user else "неизвестен"
    return (
        f"Нет доступа. Ваш Telegram ID: {uid}\n"
        "Если вы владелец бота, добавьте этот ID в переменную ADMIN_IDS на Render "
        "(несколько ID через запятую) и дождитесь перезапуска."
    )


async def require_bot_admin(update: Update) -> bool:
    """Проверка для /top, /untop, /tops: админ бота и разрешённый чат. Отказ — с понятным ответом."""
    chat, user, msg = update.effective_chat, update.effective_user, update.effective_message
    if chat.type not in (ChatType.PRIVATE, ChatType.GROUP, ChatType.SUPERGROUP):
        return False
    if not is_bot_admin(user):
        if chat.type == ChatType.PRIVATE:
            await msg.reply_text(no_access_text(user))
        elif chat.id in allowed_chats:
            await msg.reply_text("Эта команда только для админов бота.")
        return False
    if chat.type != ChatType.PRIVATE and chat.id not in allowed_chats:
        await msg.reply_text("Этот чат не добавлен в список. Напишите здесь /addchat.")
        return False
    return True


async def is_admin(update: Update, context: ContextTypes.DEFAULT_TYPE) -> bool:
    msg, chat, user = update.effective_message, update.effective_chat, update.effective_user
    if msg and msg.sender_chat and msg.sender_chat.id == chat.id:
        return True  # админ, пишущий анонимно
    if user is None:
        return False
    if user.id in ADMIN_IDS:
        return True
    member = await context.bot.get_chat_member(chat.id, user.id)
    return member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)


def admin_only(func):
    @functools.wraps(func)
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE):
        chat = update.effective_chat
        if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
            await update.effective_message.reply_text("Эта команда работает только в группе.")
            return
        if chat.id not in allowed_chats:
            return  # чат не в списке — бот молчит
        if not await is_admin(update, context):
            await update.effective_message.reply_text("Команда только для админов.")
            return
        await func(update, context)

    return wrapper


async def prompt_numbers(context, chat_id, user, game):
    """Просит человека прислать числа прямо в чат."""
    pending.add((chat_id, user.id))
    key, label = user_key_label(user)
    if key in game["players"] and is_top(game, key):
        how = str(BINGO_COUNT + 1)  # перезапись топа — только с 6 числами
    elif is_top(game, key):
        how = f"{BINGO_COUNT} или {BINGO_COUNT + 1}"
    else:
        how = str(BINGO_COUNT)
    await context.bot.send_message(
        chat_id,
        f"{label}, отправьте {how} разных чисел от {BINGO_MIN} до {BINGO_MAX} "
        f"через пробел, например: 7 23 45 68 91",
        parse_mode=ParseMode.HTML,
        reply_markup=ForceReply(selective=True, input_field_placeholder="7 23 45 68 91"),
    )


def register_bingo(game, key, label, nums):
    old = game["players"].get(key)
    game["players"][key] = {
        "label": label,
        "numbers": nums,
        "strikes": old["strikes"] if old else 0,
    }


def bingo_limit_error(game, key, nums):
    """Лимит записи в бинго: одна карточка. Перезаписаться может только топ — с 6 числами."""
    old = game["players"].get(key)
    if not old or len(nums) > len(old["numbers"]):
        return None
    if is_top(game, key) and len(old["numbers"]) == BINGO_COUNT:
        return "уже записан(а). Перезаписаться можно только с 6 числами."
    if is_top(game, key):
        return "уже записан(а) с 6 числами."
    return "уже записан(а), лимит — одна запись."


def bingo_prompt_error(game, key):
    """Можно ли вообще просить числа у этого человека (кнопка / «@»)."""
    old = game["players"].get(key)
    if not old:
        return None
    if is_top(game, key) and len(old["numbers"]) == BINGO_COUNT:
        return None  # топ может перезаписаться с 6 числами
    return "Вы уже записаны." if not is_top(game, key) else "Вы уже записаны с 6 числами."


def target_from(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Кого имеем в виду в /top, /vtop, /untop: @юзер в аргументе или ответ на сообщение."""
    if context.args:
        m = re.fullmatch(r"@(\w{3,})", context.args[0])
        if m:
            return "@" + m.group(1).lower(), "@" + m.group(1)
    r = update.effective_message.reply_to_message
    if r and r.from_user and not r.from_user.is_bot:
        return user_key_label(r.from_user)
    return None


# ---------------------------------------------------------------- commands

async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.type != ChatType.PRIVATE:
        return
    arg = context.args[0] if context.args else ""
    m = re.fullmatch(r"cfg_(-?\d+)", arg)
    if m:  # переход из группы по кнопке «Открыть настройки»
        chat_id = int(m.group(1))
        if await can_manage(context.bot, chat_id, update.effective_user):
            text, markup = main_menu(chat_id)
            await update.message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
        else:
            await update.message.reply_text("Нет доступа к настройкам этого чата.")
        return
    await update.message.reply_text(
        "Привет! Я бот для игр и защиты группы. Игры запускают админы командой /games, "
        "настройки чата открываются здесь: /settings."
    )


GAME_NAMES = {"bingo": "🎯 Бинго", "roulette": "🎰 Рулетка"}


def new_game(kind: str) -> dict:
    return {
        "type": kind,
        "closed": False,
        "players": {},
        "msg_id": None,
        "board_msg_id": None,
        "drawn": [],
        "drawn_set": set(),
        "banned": set(),
        "vtops": set(),  # топы только на эту игру
    }


@admin_only
async def cmd_games(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/games — выбор игры кнопками."""
    chat_id = update.effective_chat.id
    game = games.get(chat_id)
    if game:
        await update.effective_message.reply_text(
            f"Сейчас идёт игра: {GAME_NAMES[game['type']]}. Завершить: /stopgame"
        )
        return
    kb = InlineKeyboardMarkup([
        [btn("🎯 Бинго", "game:bingo"), btn("🎰 Рулетка", "game:roulette")],
        [btn("✖️ Отмена", "game:cancel")],
    ])
    await update.effective_message.reply_text("🎮 Выберите игру:", reply_markup=kb)


async def on_game_choice(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Нажатие на игру в /games: это же сообщение превращается в список записи."""
    q = update.callback_query
    chat_id = q.message.chat_id
    m = re.fullmatch(r"game:(bingo|roulette|cancel)", q.data or "")
    if not m or chat_id not in allowed_chats:
        await q.answer()
        return
    if not await can_manage(context.bot, chat_id, q.from_user):
        await q.answer("Игры запускают только админы.", show_alert=True)
        return
    kind = m.group(1)
    if kind == "cancel":
        await q.answer()
        try:
            await q.message.delete()
        except Exception:
            await q.edit_message_text("Отменено.")
        return
    if chat_id in games:
        await q.answer("Игра уже идёт. Завершить: /stopgame", show_alert=True)
        return
    game = new_game(kind)
    game["msg_id"] = q.message.message_id
    games[chat_id] = game
    await q.answer()
    await q.edit_message_text(render(game), parse_mode=ParseMode.HTML, reply_markup=keyboard(game))


async def cmd_bingo(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/bingo во время игры — заявка на победу (как слово «бинго»). Запуск игр — через /games."""
    chat = update.effective_chat
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
        await update.effective_message.reply_text("Эта команда работает только в группе.")
        return
    if chat.id not in allowed_chats:
        return
    game = games.get(chat.id)
    if game and game["type"] == "bingo":
        await bingo_claim(update, context, game)  # игрок написал /bingo вместо «бинго»
        return
    if await is_admin(update, context):
        await update.effective_message.reply_text("Игры запускаются командой /games.")


@admin_only
async def cmd_close(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    game = games.get(chat_id)
    if not game:
        await update.effective_message.reply_text("Нет активной игры.")
        return
    if game["closed"]:
        await update.effective_message.reply_text("Список уже закрыт.")
        return
    if not game["players"]:
        await update.effective_message.reply_text("Список пуст, закрывать нечего.")
        return
    game["closed"] = True
    pending.difference_update({p for p in pending if p[0] == chat_id})
    await refresh(context.bot, chat_id, game)
    nxt = "/random" if game["type"] == "roulette" else "/line n"
    await update.effective_message.reply_text(
        f"🔒 Список закрыт. Участников: {len(game['players'])}. Дальше: {nxt}"
    )
    if game["type"] == "bingo":
        await update_board(context.bot, chat_id, game)


@admin_only
async def cmd_random(update: Update, context: ContextTypes.DEFAULT_TYPE):
    game = games.get(update.effective_chat.id)
    if not game or game["type"] != "roulette":
        await update.effective_message.reply_text("Рулетка сейчас не запущена.")
        return
    if not game["closed"]:
        await update.effective_message.reply_text("Сначала закройте список: /close")
        return
    players = list(game["players"].values())
    total = len(players)

    chat_id = update.effective_chat.id
    queue = rig_roulette.get(chat_id)
    n = None
    if queue:
        # гарантированное число: берём первое из очереди, если оно укладывается в число игроков
        candidate = queue[0]
        if 1 <= candidate <= total:
            n = queue.popleft()
            if not queue:
                rig_roulette.pop(chat_id, None)
        # если candidate > total — оставляем в очереди, ждём /random с большим числом игроков
    if n is None:
        n = random.randint(1, total)

    await update.effective_message.reply_text(
        f"🎲 Выпало число <b>{n}</b>",
        parse_mode=ParseMode.HTML,
    )


@admin_only
async def cmd_line(update: Update, context: ContextTypes.DEFAULT_TYPE):
    game = games.get(update.effective_chat.id)
    if not game or game["type"] != "bingo":
        await update.effective_message.reply_text("Бинго сейчас не запущено.")
        return
    if not game["closed"]:
        await update.effective_message.reply_text("Сначала закройте список: /close")
        return
    rows_count = 1
    if context.args:
        a = context.args[0]
        if not (is_num(a) and 1 <= int(a) <= 5):
            await update.effective_message.reply_text("Использование: /line n, где n от 1 до 5")
            return
        rows_count = int(a)

    chat_id = update.effective_chat.id
    queue = rig_bingo.get(chat_id)

    def build_row() -> list[int]:
        """Одна строка из 5 чисел: сначала из очереди подкрутки (до 5), остаток — рандом без дублей в строке."""
        guaranteed: list[int] = []
        if queue:
            while queue and len(guaranteed) < BINGO_COUNT:
                guaranteed.append(queue.popleft())
            if not queue:
                rig_bingo.pop(chat_id, None)
        slots_left = BINGO_COUNT - len(guaranteed)
        pool = [x for x in range(BINGO_MIN, BINGO_MAX + 1) if x not in guaranteed]
        extra = random.sample(pool, slots_left) if slots_left else []
        row = guaranteed + extra
        random.shuffle(row)  # порядок в строке тоже случайный
        return row

    lines = []
    for i in range(rows_count):
        row = build_row()
        game["drawn"].extend(row)
        game["drawn_set"].update(row)
        lines.append(f"{i + 1}) " + "  ".join(f"{x}" for x in row))
    await update.effective_message.reply_text("🎯 Выпало:\n" + "\n".join(lines))
    await refresh(context.bot, update.effective_chat.id, game)
    await update_board(context.bot, update.effective_chat.id, game)


async def cmd_check(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat = update.effective_chat
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP) or chat.id not in allowed_chats:
        return
    game = games.get(chat.id)
    if not game or game["type"] != "bingo":
        return
    if not context.args:
        # без аргументов: проверяем числа того, кто написал
        key, _ = user_key_label(update.effective_user)
        player = game["players"].get(key)
        if not player:
            await update.effective_message.reply_text("Вас нет в списке.")
            return
        drawn = game["drawn_set"]
        marks = " ".join(f"{n}{'✅' if n in drawn else '❌'}" for n in player["numbers"])
        text = f"{player['label']}: {marks}"
        if sum(1 for n in player["numbers"] if n in drawn) >= BINGO_COUNT:
            text += "\nМожно писать «бинго»!"
        await update.effective_message.reply_text(text, parse_mode=ParseMode.HTML)
        return
    if len(context.args) > BINGO_COUNT or not all(is_num(a) for a in context.args):
        await update.effective_message.reply_text(f"Использование: /check n n n (от 1 до {BINGO_COUNT} чисел)")
        return
    parts = []
    for a in context.args:
        n = int(a)
        parts.append(f"{n} {'✅' if n in game['drawn_set'] else '❌'}")
    await update.effective_message.reply_text("  ".join(parts))


@admin_only
async def cmd_stopgame(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    game = games.pop(chat_id, None)
    if not game:
        await update.effective_message.reply_text("Нет активной игры.")
        return
    rig_roulette.pop(chat_id, None)  # сброс подкрутки вместе с игрой
    rig_bingo.pop(chat_id, None)
    pending.difference_update({p for p in pending if p[0] == chat_id})
    try:
        await context.bot.edit_message_reply_markup(chat_id, game["msg_id"], reply_markup=None)
    except BadRequest:
        pass
    if game.get("board_msg_id"):  # открепляем список строк
        try:
            await context.bot.unpin_chat_message(chat_id, game["board_msg_id"])
        except Exception as e:
            log.warning("не удалось открепить: %s", e)
    await update.effective_message.reply_text(
        "🛑 Игра завершена. Бот не реагирует на сообщения, пока не запущена новая игра."
    )

# ---------------------------------------------------------------- подкрутка (только админы бота)

RIG_HINT = (
    "Команды подкрутки (только админы бота):\n"
    "• /nran N — следующее число в рулетке будет N\n"
    "• /nbn N1 N2 ... — эти числа «вплавляются» в следующие строки /line\n"
    "• /clearrig — очистить очереди\n"
    "В личке первым аргументом укажите ID чата, например: /nran -1001234567890 42"
)


async def _rig_target_chat(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """В каком чате применяем подкрутку: в группе — этот чат, в личке — chat_id из аргумента.
    -> (chat_id, ошибка_текст или None)."""
    chat = update.effective_chat
    if chat.type in (ChatType.GROUP, ChatType.SUPERGROUP):
        if chat.id not in allowed_chats:
            return None, "Этот чат не в списке разрешённых."
        return chat.id, None
    # личка: нужен chat_id явно
    args = list(context.args or [])
    if args and re.fullmatch(r"-?\d+", args[0]):
        cid = int(args[0])
        if cid not in allowed_chats:
            return None, f"Чат {cid} не в списке разрешённых."
        context.args = args[1:]  # остаток — числа
        return cid, None
    return None, (
        "В личке укажите ID чата первым аргументом, например:\n"
        "/nran -1001234567890 42\n"
        "/nbn -1001234567890 5 17 42\n\n"
        "ID чата виден в его настройках (или через любого другого бота-админа)."
    )


async def cmd_nran(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/nran N — гарантировать число N в следующем /random."""
    msg, user = update.effective_message, update.effective_user
    if not is_bot_admin(user):
        if update.effective_chat.type == ChatType.PRIVATE:
            await msg.reply_text(no_access_text(user))
        else:
            await msg.reply_text("Эта команда только для админов бота.")
        return
    chat_id, err = await _rig_target_chat(update, context)
    if err:
        await msg.reply_text(err)
        return
    if not context.args or not is_num(context.args[0]):
        await msg.reply_text("Использование: /nran N (N — число, которое выпадет в следующем /random)")
        return
    n = int(context.args[0])
    rig_roulette.setdefault(chat_id, deque()).append(n)
    await msg.reply_text(
        f"✅ В чате {chat_id}: следующее число в рулетке будет {n} "
        f"(если в /random будет не меньше {n} игроков)."
    )


async def cmd_nbn(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/nbn N1 N2 ... — гарантировать эти числа в следующих строках /line."""
    msg, user = update.effective_message, update.effective_user
    if not is_bot_admin(user):
        if update.effective_chat.type == ChatType.PRIVATE:
            await msg.reply_text(no_access_text(user))
        else:
            await msg.reply_text("Эта команда только для админов бота.")
        return
    chat_id, err = await _rig_target_chat(update, context)
    if err:
        await msg.reply_text(err)
        return
    if not context.args or not all(is_num(a) for a in context.args):
        await msg.reply_text("Использование: /nbn N1 N2 N3 ... (числа от 1 до 100)")
        return
    nums = [int(a) for a in context.args]
    if any(not BINGO_MIN <= n <= BINGO_MAX for n in nums):
        await msg.reply_text(f"Все числа должны быть от {BINGO_MIN} до {BINGO_MAX}.")
        return
    q = rig_bingo.setdefault(chat_id, deque())
    for n in nums:
        q.append(n)
    await msg.reply_text(
        f"✅ В чате {chat_id} в очередь бинго добавлено {len(nums)}: "
        f"{' '.join(map(str, nums))}. Всего в очереди: {len(q)}.\n"
        "Они «вплавляются» в случайные позиции следующих строк /line. "
        "Если в следующий /line помещаются не все — остаток перейдёт на следующие вызовы."
    )


async def cmd_clearrig(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/clearrig [chat_id] — очистить очереди подкрутки."""
    msg, user = update.effective_message, update.effective_user
    if not is_bot_admin(user):
        if update.effective_chat.type == ChatType.PRIVATE:
            await msg.reply_text(no_access_text(user))
        else:
            await msg.reply_text("Эта команда только для админов бота.")
        return
    chat_id, err = await _rig_target_chat(update, context)
    if err:
        await msg.reply_text(err)
        return
    rig_roulette.pop(chat_id, None)
    rig_bingo.pop(chat_id, None)
    await msg.reply_text(f"🧹 Очереди подкрутки для чата {chat_id} очищены.")

@admin_only
async def cmd_delplayer(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/delplayer @юзер (или номер из списка, или ответом на сообщение) — убрать человека из списка текущей игры."""
    msg, chat_id = update.effective_message, update.effective_chat.id
    game = games.get(chat_id)
    if not game:
        await msg.reply_text("Сейчас нет игры.")
        return
    players = game["players"]
    arg = context.args[0] if context.args else ""
    if is_num(arg) and 1 <= int(arg) <= len(players):  # номер строки из списка
        keys = [list(players)[int(arg) - 1]]
        uid = key_uid(players[keys[0]].get("owner", keys[0]))
    else:
        t, _ = target_and_rest(update, context)
        if not t:
            await msg.reply_text(
                "Использование: /delplayer @юзер, /delplayer номер (из списка) или ответом на сообщение игрока.\n"
                "Убирает человека из списка текущей игры. Чтобы запретить ему записываться, добавьте его в чёрный список (/ablack)."
            )
            return
        key, _label, uid = t
        uid = uid or key_uid(key)
        keys = [
            k for k, pl in players.items()
            if pl.get("owner", k) == key or (uid and key_uid(pl.get("owner", k)) == uid)
        ]
    if not keys:
        await msg.reply_text("Этого человека нет в списке игры.")
        return
    label = players[keys[0]]["label"]
    for k in keys:
        del players[k]
    if uid:
        pending.discard((chat_id, uid))
    await refresh(context.bot, chat_id, game)
    more = f" ({len(keys)} записи)" if len(keys) > 1 else ""
    await msg.reply_text(f"🗑 {label} убран из списка игры{more}. Участников: {len(players)}.", parse_mode=ParseMode.HTML)


# ---------------------------------------------------------------- топы

@admin_only
async def cmd_vtop(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Топ только на текущую игру."""
    msg = update.effective_message
    game = games.get(update.effective_chat.id)
    if not game:
        await msg.reply_text("Нет активной игры.")
        return
    t = target_from(update, context)
    if not t:
        await msg.reply_text("Использование: /vtop @юзер (или ответом на сообщение игрока)")
        return
    key, label = t
    game["vtops"].add(key)
    what = "2 записи в рулетке" if game["type"] == "roulette" else "запись с 6 числами"
    await msg.reply_text(f"⭐ {label} — топ на эту игру: {what}.", parse_mode=ParseMode.HTML)


async def cmd_top(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Топ на постоянной основе (только админы бота из ADMIN_IDS)."""
    chat, msg = update.effective_chat, update.effective_message
    if not await require_bot_admin(update):
        return
    t, _ = target_and_rest(update, context)
    if not t:
        await msg.reply_text("Использование: /top @юзер (или ID, или ответом на сообщение игрока)")
        return
    key, label, uid = t
    key = perm_top_uids.get(uid) or key  # уже топ под старым ником — обновляем ту же запись
    ok = await storage_add_top(key, label, uid)
    text = f"⭐ {label} теперь топ на постоянной основе."
    if not ok:
        text += "\n⚠️ Не удалось сохранить в базу, после перезапуска топ пропадёт."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


async def cmd_untop(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat, msg = update.effective_chat, update.effective_message
    if not await require_bot_admin(update):
        return
    t, _ = target_and_rest(update, context)
    if not t:
        await msg.reply_text("Использование: /untop @юзер (или ID, или ответом на сообщение игрока)")
        return
    key, label, uid = t
    game = games.get(chat.id)
    if game:
        game["vtops"].discard(key)
    if key not in perm_tops:
        key = perm_top_uids.get(uid or key_uid(key), key)
    if key not in perm_tops:
        await msg.reply_text(f"{label} не в списке постоянных топов.", parse_mode=ParseMode.HTML)
        return
    ok = await storage_del_top(key)
    text = f"{label} больше не топ."
    if not ok:
        text += "\n⚠️ Не удалось удалить из базы."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


async def cmd_tops(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat, msg = update.effective_chat, update.effective_message
    if not await require_bot_admin(update):
        return
    if not perm_tops:
        await msg.reply_text("Постоянных топов пока нет. Добавить: /top @юзер")
        return
    lines = [f"{i}. {label}" for i, label in enumerate(perm_tops.values(), 1)]
    await msg.reply_text("⭐ Постоянные топы:\n" + "\n".join(lines), parse_mode=ParseMode.HTML)


# ---------------------------------------------------------------- должники и чёрный список (только админы бота)

def actor(update: Update) -> str:
    u = update.effective_user
    return user_key_label(u)[1] if u else "админ"


def target_and_rest(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """(ключ, подпись, ID или None) и остаток аргументов: «@юзер текст», «ID текст» или ответом на сообщение."""
    args = list(context.args or [])
    if args:
        m = re.fullmatch(r"@(\w{3,})", args[0])
        if m:
            low = m.group(1).lower()
            return ("@" + low, "@" + m.group(1), seen_users.get(low)), args[1:]
        if re.fullmatch(r"\d{5,}", args[0]):
            uid = int(args[0])
            return (f"id:{uid}", f'<a href="tg://user?id={uid}">{uid}</a>', uid), args[1:]
    r = update.effective_message.reply_to_message
    if r and r.from_user and not r.from_user.is_bot:
        key, label = user_key_label(r.from_user)
        return (key, label, r.from_user.id), args
    return None, args


async def cmd_adolg(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if not await require_bot_admin(update):
        return
    t, rest = target_and_rest(update, context)
    title = " ".join(rest).strip()[:100]
    if not t or not title:
        await msg.reply_text("Использование: /adolg @юзер название (или ID, или ответом на сообщение)")
        return
    key, label, uid = t
    new_id = await storage_add_debt(key, label, title, uid)
    if new_id is None:
        await msg.reply_text("⚠️ " + db_fail_text() + "\nПопробуйте ещё раз.")
        return
    await msg.reply_text(
        f"💸 Долг №{new_id}: {label} — {html.escape(title)}", parse_mode=ParseMode.HTML
    )


async def cmd_dolg(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if not await require_bot_admin(update):
        return
    if not debts:
        await msg.reply_text("Должников нет.")
        return
    lines = [
        f"№{i} — {d['label']} — {html.escape(d['title'])}" for i, d in sorted(debts.items())
    ]
    await msg.reply_text(
        "💸 Список должников:\n" + "\n".join(lines) + "\n\nУдалить: /ddolg номер",
        parse_mode=ParseMode.HTML,
    )


async def cmd_ddolg(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if not await require_bot_admin(update):
        return
    if not context.args or not is_num(context.args[0]):
        await msg.reply_text("Использование: /ddolg номер_долга (номера в /dolg)")
        return
    n = int(context.args[0])
    d = debts.get(n)
    if not d:
        await msg.reply_text("Долга с таким номером нет. Смотрите /dolg")
        return
    ok = await storage_del_debt(n)
    text = f"✅ Долг №{n} удалён: {d['label']} — {html.escape(d['title'])}"
    if not ok:
        text += "\n⚠️ Не удалось удалить из базы."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


async def cmd_ablack(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if not await require_bot_admin(update):
        return
    t, rest = target_and_rest(update, context)
    if not t:
        await msg.reply_text("Использование: /ablack @юзер [причина] (или ID, или ответом на сообщение)")
        return
    key, label, uid = t
    old_key, _ = find_black(key, uid)  # человек уже в списке под старым ником — обновляем ту же запись
    if old_key:
        key = old_key
    reason = " ".join(rest).strip()[:100]
    ok = await storage_add_black(key, label, reason, uid)
    text = f"🚫 {label} добавлен в черный список."
    if reason:
        text += f"\nПричина: {html.escape(reason)}"
    if not ok:
        text += "\n⚠️ Не удалось сохранить в базу, после перезапуска запись пропадёт."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


async def cmd_dblack(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if not await require_bot_admin(update):
        return
    key = None
    arg = context.args[0] if context.args else ""
    items = list(blacklist)
    if is_num(arg) and 1 <= int(arg) <= len(items):  # номер из /black
        key = items[int(arg) - 1]
    else:
        t, _ = target_and_rest(update, context)
        if not t:
            await msg.reply_text("Использование: /dblack @юзер, ID или номер из /black")
            return
        key, _entry = find_black(t[0], t[2])
    if key is None or key not in blacklist:
        await msg.reply_text("Этого человека нет в черном списке. Смотрите /black")
        return
    label = blacklist[key]["label"]
    ok = await storage_del_black(key)
    text = f"✅ {label} убран из черного списка."
    if not ok:
        text += "\n⚠️ Не удалось удалить из базы."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


async def cmd_black(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if not await require_bot_admin(update):
        return
    if not blacklist:
        await msg.reply_text("Черный список пуст.")
        return
    lines = []
    for i, b in enumerate(blacklist.values(), 1):
        line = f"{i}. {b['label']}"
        if b.get("reason"):
            line += f" — {html.escape(b['reason'])}"
        lines.append(line)
    await msg.reply_text(
        "🚫 Черный список:\n" + "\n".join(lines) + "\n\nУбрать: /dblack @юзер или номер",
        parse_mode=ParseMode.HTML,
    )


# ---------------------------------------------------------------- триггеры

KIND_NAMES = {
    "text": "текст",
    "sticker": "стикер",
    "photo": "фото",
    "animation": "гифка",
    "video": "видео",
    "video_note": "кружок",
    "voice": "голосовое",
    "audio": "аудио",
    "document": "файл",
    "forward": "сообщение",
}

TRIGGER_USAGE = (
    "Как добавить триггер:\n"
    "• ответьте на сообщение (стикер, фото, гифку, текст…) командой /atrigger слово — "
    "бот спросит, отправлять его от лица бота или пересланным\n"
    "• /atrigger слово | текст — простой текстовый ответ от лица бота\n"
    "У каждого чата свои триггеры: в группе команда добавляет триггер этой группе, "
    "в личке бот спросит, для какого чата.\n"
    "Фраза может состоять из нескольких слов. Триггер срабатывает, только когда сообщение "
    "целиком совпадает с фразой (регистр букв не важен)."
)


def extract_content(r):
    """Что бот будет отправлять копией: (тип, file_id, текст/подпись в HTML) или None."""
    cap = r.caption_html if r.caption else None
    if r.sticker:
        return "sticker", r.sticker.file_id, None
    if r.photo:
        return "photo", r.photo[-1].file_id, cap
    if r.animation:  # гифка приходит и как animation, и как document — проверяем раньше
        return "animation", r.animation.file_id, cap
    if r.video:
        return "video", r.video.file_id, cap
    if r.video_note:
        return "video_note", r.video_note.file_id, None
    if r.voice:
        return "voice", r.voice.file_id, cap
    if r.audio:
        return "audio", r.audio.file_id, cap
    if r.document:
        return "document", r.document.file_id, cap
    if r.text:
        return "text", None, r.text_html
    return None


def trigger_mode_name(t) -> str:
    name = KIND_NAMES.get(t["kind"], t["kind"])
    if t.get("src_msg"):
        return "↪️ пересылка" + ("" if t["kind"] == "forward" else f" ({name})")
    return f"📤 от лица бота ({name})"


def trigger_saved_text(tid: int) -> str:
    t = triggers[tid]
    title = html.escape(allowed_chats.get(t.get("chat_id"), "?"))
    text = f"✅ Триггер №{tid} в чате «{title}»: «{html.escape(t['phrase'])}» → {trigger_mode_name(t)}"
    text += "\nСрабатывает, когда сообщение целиком совпадает с фразой (регистр не важен)."
    if t.get("src_msg"):
        text += (
            "\n\nНе удаляйте исходное сообщение из этого чата: бот пересылает именно его. "
            "Если оно пропадёт, бот отправит обычную копию без премиум-эффектов."
        )
    return text


def chat_question(token: int, p: dict):
    """Шаг 1 (только в личке): для какого чата триггер."""
    rows = [
        [InlineKeyboardButton(f"💬 {title[:40]}", callback_data=f"tg:{token}:c{cid}")]
        for cid, title in list(allowed_chats.items())[:50]
    ]
    rows.append([InlineKeyboardButton("✖️ Отмена", callback_data=f"tg:{token}:cancel")])
    text = (
        f"Для какого чата триггер «{html.escape(p['phrase'])}»?\n"
        "У каждого чата свои триггеры: в других чатах он срабатывать не будет."
    )
    return text, InlineKeyboardMarkup(rows)


def mode_question(token: int, p: dict):
    """Шаг 2: как отправлять — от лица бота или пересланным."""
    row = []
    if p["content"] is not None:
        row.append(InlineKeyboardButton("📤 От лица бота", callback_data=f"tg:{token}:bot"))
    row.append(InlineKeyboardButton("↪️ Пересланное", callback_data=f"tg:{token}:fwd"))
    kb = InlineKeyboardMarkup([row, [InlineKeyboardButton("✖️ Отмена", callback_data=f"tg:{token}:cancel")]])
    title = html.escape(allowed_chats.get(p.get("chat_id"), "?"))
    text = (
        f"Чат «{title}». Как отправлять триггер «{html.escape(p['phrase'])}»?\n\n"
        "📤 <b>От лица бота</b> — бот пришлёт копию, без пометки «Переслано» "
        "(премиум-эффекты не сохраняются).\n"
        "↪️ <b>Пересланное</b> — бот перешлёт исходное сообщение целиком "
        "(сохраняются премиум-стикеры и эмодзи)."
    )
    if p["content"] is None:
        text += "\n\nЭто сообщение нельзя отправить копией, доступна только пересылка."
    return text, kb


async def cmd_atrigger(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global trigger_seq
    msg, chat = update.effective_message, update.effective_chat
    if not await require_bot_admin(update):
        return
    first = (msg.text or "").split(None, 1)
    raw = first[1] if len(first) > 1 else ""
    phrase, _, inline = raw.partition("|")
    phrase, inline = phrase.strip(), inline.strip()
    if not phrase:
        await msg.reply_text(TRIGGER_USAGE)
        return
    if not 2 <= len(phrase) <= 100:
        await msg.reply_text("Фраза должна быть от 2 до 100 символов.")
        return
    r = msg.reply_to_message
    target = None if chat.type == ChatType.PRIVATE else chat.id  # в группе триггер принадлежит этой группе
    if not r and not inline:
        await msg.reply_text(TRIGGER_USAGE)
        return
    if not r and target is not None:
        # текст прямо в команде, выбирать нечего: это сообщение от лица бота
        tid = await storage_set_trigger(phrase, "text", None, html.escape(inline), chat_id=target)
        if tid is None:
            await msg.reply_text("⚠️ " + db_fail_text() + "\nПопробуйте ещё раз.")
            return
        await msg.reply_text(trigger_saved_text(tid), parse_mode=ParseMode.HTML)
        return
    now = time.monotonic()
    for k in [k for k, v in pending_triggers.items() if now - v["ts"] > 900]:
        del pending_triggers[k]
    trigger_seq += 1
    if r:
        p = {"phrase": phrase, "content": extract_content(r), "src_chat": r.chat.id, "src_msg": r.message_id,
             "chat_id": target, "fixed": False, "ts": now}
    else:  # текст из команды в личке: после выбора чата сохраняем сразу
        p = {"phrase": phrase, "content": ("text", None, html.escape(inline)), "src_chat": None, "src_msg": None,
             "chat_id": None, "fixed": True, "ts": now}
    pending_triggers[trigger_seq] = p
    text, kb = mode_question(trigger_seq, p) if target is not None else chat_question(trigger_seq, p)
    await msg.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)


async def on_trigger_choice(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_bot_admin(q.from_user):
        await q.answer("Только для админов бота.", show_alert=True)
        return
    m = re.fullmatch(r"tg:(\d+):(bot|fwd|cancel|c-?\d+)", q.data or "")
    if not m:
        await q.answer()
        return
    token, action = int(m.group(1)), m.group(2)
    p = pending_triggers.get(token)
    if not p:
        await q.answer("Время вышло. Повторите /atrigger.", show_alert=True)
        try:
            await q.edit_message_reply_markup(reply_markup=None)
        except Exception:
            pass
        return
    if action == "cancel":
        pending_triggers.pop(token, None)
        await q.answer()
        await q.edit_message_text("Отменено.")
        return
    if action.startswith("c"):  # выбран чат
        cid = int(action[1:])
        if cid not in allowed_chats:
            await q.answer("Этого чата нет в списке бота.", show_alert=True)
            return
        p["chat_id"] = cid
        if p["fixed"]:
            kind, file_id, text = p["content"]
            tid = await storage_set_trigger(p["phrase"], kind, file_id, text, chat_id=cid)
            if tid is None:
                await q.answer(db_fail_text() + " Попробуйте ещё раз.", show_alert=True)
                return
            pending_triggers.pop(token, None)
            await q.answer("Готово")
            await q.edit_message_text(trigger_saved_text(tid), parse_mode=ParseMode.HTML)
            return
        text, kb = mode_question(token, p)
        await q.answer()
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)
        return
    if p.get("chat_id") is None:
        await q.answer("Сначала выберите чат.", show_alert=True)
        return
    if action == "bot":
        if p["content"] is None:
            await q.answer("Это сообщение нельзя отправить копией. Выберите пересылку.", show_alert=True)
            return
        kind, file_id, text = p["content"]
        src_chat = src_msg = None
    else:
        kind, file_id, text = p["content"] or ("forward", None, None)
        src_chat, src_msg = p["src_chat"], p["src_msg"]
    tid = await storage_set_trigger(p["phrase"], kind, file_id, text, src_chat, src_msg, p["chat_id"])
    if tid is None:
        await q.answer(db_fail_text() + " Попробуйте ещё раз.", show_alert=True)
        return
    pending_triggers.pop(token, None)
    await q.answer("Готово")
    await q.edit_message_text(trigger_saved_text(tid), parse_mode=ParseMode.HTML)


async def cmd_triggers(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat = update.effective_message, update.effective_chat
    if not await require_bot_admin(update):
        return
    private = chat.type == ChatType.PRIVATE
    line = lambda i, t: f"№{i} — «{html.escape(t['phrase'])}» → {trigger_mode_name(t)}"
    if private:  # в личке — по всем чатам, сгруппировано
        blocks = []
        for cid, title in allowed_chats.items():
            items = [(i, t) for i, t in sorted(triggers.items()) if t.get("chat_id") == cid]
            if items:
                blocks.append(f"💬 <b>{html.escape(title)}</b>\n" + "\n".join(line(i, t) for i, t in items))
        text = "🔔 Триггеры по чатам:\n\n" + "\n\n".join(blocks) if blocks else ""
    else:
        items = [(i, t) for i, t in sorted(triggers.items()) if t.get("chat_id") == chat.id]
        text = "🔔 Триггеры этого чата:\n" + "\n".join(line(i, t) for i, t in items) if items else ""
    if not text:
        await msg.reply_text(
            "Триггеров нет. Добавить: /atrigger слово (ответом на сообщение)"
            + ("" if private else " — триггер появится в этом чате.")
        )
        return
    if len(text) > 3900:
        text = text[:3900] + "\n…"
    await msg.reply_text(text + "\n\nУдалить: /dtrigger номер", parse_mode=ParseMode.HTML)


async def cmd_dtrigger(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat = update.effective_message, update.effective_chat
    if not await require_bot_admin(update):
        return
    private = chat.type == ChatType.PRIVATE
    first = (msg.text or "").split(None, 1)
    raw = first[1].strip() if len(first) > 1 else ""
    if not raw:
        await msg.reply_text("Использование: /dtrigger номер (или сама фраза). Список: /triggers")
        return
    mine = lambda t: private or t.get("chat_id") == chat.id  # в группе видны только триггеры этой группы
    tid = None
    if is_num(raw) and int(raw) in triggers and mine(triggers[int(raw)]):
        tid = int(raw)
    else:
        found = [i for i, t in triggers.items() if t["phrase"] == raw.lower() and mine(t)]
        if len(found) > 1:
            await msg.reply_text("Такая фраза есть в нескольких чатах. Удалите по номеру: "
                                 + ", ".join(f"№{i}" for i in found) + " (список: /triggers)")
            return
        if found:
            tid = found[0]
    if tid is None:
        await msg.reply_text("Такого триггера нет. Смотрите /triggers")
        return
    t = triggers[tid]
    title = html.escape(allowed_chats.get(t.get("chat_id"), "?"))
    ok = await storage_del_trigger(tid)
    text = f"🗑 Триггер №{tid} удалён (чат «{title}»): «{html.escape(t['phrase'])}»"
    if not ok:
        text += "\n⚠️ Не удалось удалить из базы."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


async def send_trigger(bot, msg, t):
    # режим «пересланное»: пересылаем исходное сообщение, премиум-стикеры и эмодзи сохраняются
    if t.get("src_chat") and t.get("src_msg"):
        try:
            await bot.forward_message(
                chat_id=msg.chat_id,
                from_chat_id=t["src_chat"],
                message_id=t["src_msg"],
                message_thread_id=msg.message_thread_id if msg.is_topic_message else None,
            )
            return
        except Exception as e:
            log.warning("пересылка триггера «%s» не удалась, отправляю копию: %s", t["phrase"], e)
    if t["kind"] == "forward":
        return  # копировать нечего
    kind, fid, text = t["kind"], t["file_id"], t["text"]
    cap = {"caption": text, "parse_mode": ParseMode.HTML} if text else {}
    try:
        if kind == "text":
            await msg.reply_text(text, parse_mode=ParseMode.HTML)
        elif kind == "sticker":
            await msg.reply_sticker(fid)
        elif kind == "photo":
            await msg.reply_photo(fid, **cap)
        elif kind == "animation":
            await msg.reply_animation(fid, **cap)
        elif kind == "video":
            await msg.reply_video(fid, **cap)
        elif kind == "video_note":
            await msg.reply_video_note(fid)
        elif kind == "voice":
            await msg.reply_voice(fid, **cap)
        elif kind == "audio":
            await msg.reply_audio(fid, **cap)
        elif kind == "document":
            await msg.reply_document(fid, **cap)
    except Exception as e:
        log.warning("не удалось отправить триггер «%s»: %s", t["phrase"], e)


async def on_trigger(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Срабатывает в разрешённых чатах всегда, независимо от того, идёт ли игра."""
    msg = update.effective_message
    chat_id = update.effective_chat.id
    if not msg or chat_id not in allowed_chats or not triggers:
        return
    text = msg.text or msg.caption
    if not text:
        return
    # строгое совпадение: всё сообщение целиком равно фразе, регистр букв не важен
    norm = text.strip().lower()
    for tid, t in triggers.items():
        if t.get("chat_id") == chat_id and t["phrase"] == norm:
            now = time.monotonic()
            if now - trigger_last.get((chat_id, tid), -1e9) < TRIGGER_COOLDOWN:
                return
            trigger_last[(chat_id, tid)] = now
            await send_trigger(context.bot, msg, t)
            return


# ---------------------------------------------------------------- защитник: ссылки, бан, мут, предупреждения

LINK_RX = re.compile(r"(https?://|www\.|(?:t|telegram)\.me/)", re.IGNORECASE)
SPAM_MENTIONS, SPAM_LINKS, SPAM_TAGS = 5, 3, 8  # порог антиспама: упоминаний / ссылок / хэштегов в одном сообщении
DURATION_RX = re.compile(r"(\d+)(мин|min|м|m|ч|h|д|d|н|w)")
DURATION_UNITS = {
    "мин": 60, "min": 60, "м": 60, "m": 60,
    "ч": 3600, "h": 3600,
    "д": 86400, "d": 86400,
    "н": 604800, "w": 604800,
}
EMOJI_RX = re.compile("[\U0001F000-\U0001FAFF\u2600-\u27BF\uFE0F\u200D]")
NO_TARGET = (
    "Укажите пользователя: ответьте командой на его сообщение или напишите @юзер / ID.\n"
    "(@юзер работает, если бот уже видел сообщения этого человека в чате.)"
)
DEFAULT_PERMS = {
    "can_send_messages": True, "can_send_audios": True, "can_send_documents": True,
    "can_send_photos": True, "can_send_videos": True, "can_send_video_notes": True,
    "can_send_voice_notes": True, "can_send_polls": True, "can_send_other_messages": True,
    "can_add_web_page_previews": True, "can_invite_users": True,
}


def fmt_duration(sec: int) -> str:
    d, rem = divmod(int(sec), 86400)
    h, rem = divmod(rem, 3600)
    m = rem // 60
    parts = []
    if d:
        parts.append(f"{d} д")
    if h:
        parts.append(f"{h} ч")
    if m and not d:
        parts.append(f"{m} мин")
    return " ".join(parts) or "1 мин"


def parse_duration(tokens):
    """«30м», «2ч», «1д», «1н» (или m/h/d/w) в начале аргументов -> (секунды или None, остаток текстом)."""
    if tokens:
        m = DURATION_RX.fullmatch(tokens[0].lower())
        if m:
            secs = int(m.group(1)) * DURATION_UNITS[m.group(2)]
            if secs >= 60:
                return secs, " ".join(tokens[1:]).strip()
    return None, " ".join(tokens).strip()


def has_link(msg) -> bool:
    for e in list(msg.entities or ()) + list(msg.caption_entities or ()):
        if e.type in ("url", "text_link"):
            return True
    return bool(LINK_RX.search(msg.text or msg.caption or ""))


def link_allowed(chat_id: int, user) -> bool:
    allowed = link_allow.get(chat_id, {})
    if f"id:{user.id}" in allowed:
        return True
    return bool(user.username) and ("@" + user.username.lower()) in allowed


async def tg_api(method: str, **params):
    """Прямой вызов Bot API (для новых методов, которых нет в установленной версии библиотеки)."""
    async with httpx.AsyncClient(timeout=20) as client:
        r = await client.post(f"https://api.telegram.org/bot{TOKEN}/{method}", json=params)
    data = r.json()
    if not data.get("ok"):
        raise RuntimeError(data.get("description", "ошибка Telegram"))
    return data.get("result")


async def is_exempt(bot, chat_id: int, user) -> bool:
    """Админы чата и админы бота не наказываются (статус админа кэшируется на 5 минут)."""
    if user.id in ADMIN_IDS:
        return True
    key, now = (chat_id, user.id), time.monotonic()
    cached = admin_cache.get(key)
    if cached and now - cached[0] < 300:
        return cached[1]
    try:
        member = await bot.get_chat_member(chat_id, user.id)
        res = member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)
    except Exception as e:
        log.warning("не удалось проверить статус админа: %s", e)
        res = False
    admin_cache[key] = (now, res)
    return res


async def is_protected(bot, chat_id: int, uid: int) -> bool:
    """Нельзя банить/мутить: сам бот, админы бота и админы чата."""
    if uid == bot.id or uid in ADMIN_IDS:
        return True
    try:
        member = await bot.get_chat_member(chat_id, uid)
        return member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)
    except Exception:
        return False


async def delete_later(bot, chat_id: int, message_id: int, delay: int = NOTICE_SECONDS):
    await asyncio.sleep(delay)
    try:
        await bot.delete_message(chat_id, message_id)
    except Exception:
        pass


async def notice(bot, chat_id: int, text: str, thread=None):
    """Короткое сообщение бота, которое само удаляется."""
    try:
        m = await bot.send_message(chat_id, text, parse_mode=ParseMode.HTML, message_thread_id=thread)
        spawn(delete_later(bot, chat_id, m.message_id))
    except Exception as e:
        log.warning("не удалось отправить уведомление: %s", e)


async def do_mute(bot, chat_id: int, uid: int, seconds: int):
    until = datetime.now(timezone.utc) + timedelta(seconds=seconds)
    await bot.restrict_chat_member(chat_id, uid, ChatPermissions(can_send_messages=False), until_date=until)


async def chat_default_perms(chat_id: int) -> dict:
    """Права чата по умолчанию как есть (со всеми полями, в том числе новыми)."""
    chat = await tg_api("getChat", chat_id=chat_id)
    perms = chat.get("permissions") or {}
    return {k: v for k, v in perms.items() if isinstance(v, bool)} or dict(DEFAULT_PERMS)


async def do_unmute(bot, chat_id: int, uid: int):
    perms = await chat_default_perms(chat_id)
    await tg_api("restrictChatMember", chat_id=chat_id, user_id=uid, permissions=perms)


async def apply_warn(bot, chat_id: int, uid: int, label: str, reason: str) -> str:
    """Добавляет предупреждение; на лимите — мут и сброс счётчика. Возвращает текст для чата."""
    limit = setting(chat_id, "warn_limit")
    mute_s = setting(chat_id, "warn_mute_h") * 3600
    n = warns.get((chat_id, uid), 0) + 1
    if n >= limit:
        await storage_set_warns(chat_id, uid, 0)
        try:
            await do_mute(bot, chat_id, uid, mute_s)
            return f"🔇 {label}: {n}/{limit} предупреждений ({reason}). Мут на {fmt_duration(mute_s)}."
        except Exception as e:
            log.warning("автомут не удался: %s", e)
            return f"⚠️ {label}: {n}/{limit} предупреждений ({reason}), но замутить не вышло: проверьте права бота."
    await storage_set_warns(chat_id, uid, n)
    return f"⚠️ {label}: предупреждение {n}/{limit} ({reason})."


async def violation(bot, msg, chat_id: int, user, label: str, reason: str, thread=None):
    """Нарушение: удаляем сообщение, даём предупреждение, дальше обработчики не идут."""
    try:
        await msg.delete()
    except Exception as e:
        log.warning("не удалось удалить сообщение (нужно право «Удалять сообщения»): %s", e)
        raise ApplicationHandlerStop
    text = await apply_warn(bot, chat_id, user.id, label, reason)
    await notice(bot, chat_id, text, thread)
    await log_event(bot, chat_id, f"{text}{snippet(msg)}")
    raise ApplicationHandlerStop


async def on_moderation(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Каждое сообщение в разрешённых чатах: каналы, @admin, стоп-слова, ссылки, медиа, длина, алфавиты, повторы."""
    msg, chat, user = update.effective_message, update.effective_chat, update.effective_user
    if not msg:
        return
    bot = context.bot
    thread = msg.message_thread_id if msg.is_topic_message else None

    # сообщения от имени каналов (кроме привязанного канала и анонимных админов)
    if chat.id in allowed_chats and msg.sender_chat and msg.sender_chat.id != chat.id:
        if setting(chat.id, "no_channels") and not msg.is_automatic_forward:
            try:
                await msg.delete()
                await notice(bot, chat.id, "🚫 Сообщения от имени каналов запрещены.", thread)
                await log_event(
                    bot, chat.id,
                    f"📣 Удалено сообщение от имени канала «{html.escape(msg.sender_chat.title or '')}»{snippet(msg)}",
                )
            except Exception as e:
                log.warning("не удалось удалить сообщение канала: %s", e)
            raise ApplicationHandlerStop

    if not user or user.is_bot or user.id == 777000:
        return
    if chat.id not in allowed_chats or msg.sender_chat:
        return
    await track_user(user)  # ник -> ID для /ban @юзер; привязка к долгам и чёрному списку
    await check_name_change(bot, chat.id, user, thread)
    text = msg.text or msg.caption or ""
    if text.startswith("/"):
        return
    label = user_key_label(user)[1]
    edited = update.edited_message is not None

    # @admin
    if setting(chat.id, "call_admin") and ADMIN_CALL_RX.search(text):
        await call_admins(bot, chat, msg, user)

    # стоп-слова
    words = stopwords.get(chat.id)
    if words and text:
        for w in words:
            if re.search(r"(?<!\w)" + re.escape(w) + r"(?!\w)", text, re.IGNORECASE):
                if not await is_exempt(bot, chat.id, user):
                    await violation(bot, msg, chat.id, user, label, "запрещённое слово", thread)
                break

    # ссылки
    if setting(chat.id, "antilink") and has_link(msg) and not link_allowed(chat.id, user):
        if not await is_exempt(bot, chat.id, user):
            await violation(bot, msg, chat.id, user, label, "ссылки запрещены", thread)

    # медиа
    blocked = setting(chat.id, "media_block")
    if blocked:
        hit = [k for k in media_kinds(msg) if k in blocked]
        if hit and not await is_exempt(bot, chat.id, user):
            names = ", ".join(MEDIA_NAMES[k].lower() for k in hit)
            await soft_violation(bot, msg, chat.id, user, label, f"запрещено: {names}", thread)

    # длина сообщения
    maxlen = setting(chat.id, "maxlen")
    if maxlen and len(text) > maxlen and not await is_exempt(bot, chat.id, user):
        await soft_violation(bot, msg, chat.id, user, label, f"слишком длинное сообщение ({len(text)} > {maxlen})", thread)

    # алфавиты
    for k in setting(chat.id, "alpha_block"):
        if k in ALPHA_RX and ALPHA_RX[k].search(text):
            if not await is_exempt(bot, chat.id, user):
                await soft_violation(bot, msg, chat.id, user, label, f"запрещён алфавит: {ALPHABETS[k][0].lower()}", thread)
            break

    # антиспам: массовые упоминания, много ссылок или хэштегов в одном сообщении
    if setting(chat.id, "antispam") and text:
        ents = list(msg.entities or ()) + list(msg.caption_entities or ())
        n_men = max(sum(1 for e in ents if e.type in ("mention", "text_mention")), len(re.findall(r"@\w{3,}", text)))
        n_tag = max(sum(1 for e in ents if e.type == "hashtag"), len(re.findall(r"#\w+", text)))
        n_url = 0 if link_allowed(chat.id, user) else max(
            sum(1 for e in ents if e.type in ("url", "text_link")), len(LINK_RX.findall(text))
        )
        if (n_men >= SPAM_MENTIONS or n_tag >= SPAM_TAGS or n_url >= SPAM_LINKS) and not await is_exempt(bot, chat.id, user):
            await soft_violation(bot, msg, chat.id, user, label, "похоже на спам", thread)

    # повторяющиеся сообщения
    limit = setting(chat.id, "repeat")
    if limit and text.strip() and not edited:
        norm = re.sub(r"\s+", " ", text.strip().lower())
        dq = repeat_log.setdefault((chat.id, user.id), deque())
        now = time.monotonic()
        while dq and now - dq[0][0] > REPEAT_WINDOW:
            dq.popleft()
        dq.append((now, norm))
        if sum(1 for _, t in dq if t == norm) >= limit and not await is_exempt(bot, chat.id, user):
            dq.pop()
            await soft_violation(bot, msg, chat.id, user, label, "повтор сообщения", thread)


# ---------- команды (админы чата и админы бота, в разрешённых чатах)

def resolve_target(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Кого наказываем: @юзер (если бот его видел) / ID / ответ на сообщение -> (id, подпись, остаток) или None."""
    args = list(context.args or [])
    if args:
        a = args[0]
        m = re.fullmatch(r"@(\w{3,})", a)
        if m:
            uid = seen_users.get(m.group(1).lower())
            return (uid, "@" + m.group(1), args[1:]) if uid else None
        if re.fullmatch(r"\d{5,}", a):
            return int(a), f'<a href="tg://user?id={a}">{a}</a>', args[1:]
    r = update.effective_message.reply_to_message
    if r and r.from_user:
        return r.from_user.id, user_key_label(r.from_user)[1], args
    return None


def resolve_keys(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Для списка «ссылки разрешены»: ID знать не обязательно. -> (ключи, подпись) или None."""
    args = list(context.args or [])
    if args:
        a = args[0]
        m = re.fullmatch(r"@(\w{3,})", a)
        if m:
            keys = ["@" + m.group(1).lower()]
            uid = seen_users.get(m.group(1).lower())
            if uid:
                keys.append(f"id:{uid}")
            return keys, "@" + m.group(1)
        if re.fullmatch(r"\d{5,}", a):
            return [f"id:{a}"], f'<a href="tg://user?id={a}">{a}</a>'
    r = update.effective_message.reply_to_message
    if r and r.from_user:
        keys = [f"id:{r.from_user.id}"]
        if r.from_user.username:
            keys.append("@" + r.from_user.username.lower())
        return keys, user_key_label(r.from_user)[1]
    return None


async def fail(msg, e):
    await msg.reply_text(
        "⚠️ Не получилось. Проверьте, что бот — админ группы с правами «Удалять сообщения» "
        f"и «Блокировать пользователей».\nОшибка: {e}"
    )


@admin_only
async def cmd_ban(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /ban @юзер [время] [причина]\n" + NO_TARGET)
        return
    uid, label, rest = t
    dur, reason = parse_duration(rest)
    if await is_protected(context.bot, chat_id, uid):
        await msg.reply_text("Нельзя: это админ или сам бот.")
        return
    until = datetime.now(timezone.utc) + timedelta(seconds=dur) if dur else None
    try:
        await context.bot.ban_chat_member(chat_id, uid, until_date=until)
    except Exception as e:
        await fail(msg, e)
        return
    text = f"🚫 {label} забанен" + (f" на {fmt_duration(dur)}" if dur else " навсегда") + "."
    if reason:
        text += f"\nПричина: {html.escape(reason)}"
    await msg.reply_text(text, parse_mode=ParseMode.HTML)
    await log_event(context.bot, chat_id, text.replace("забанен", "забанен админом " + actor(update), 1))


@admin_only
async def cmd_unban(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /unban @юзер (или ID)\n" + NO_TARGET)
        return
    uid, label, _ = t
    try:
        await context.bot.unban_chat_member(chat_id, uid, only_if_banned=True)
    except Exception as e:
        await fail(msg, e)
        return
    await msg.reply_text(f"✅ {label} разбанен.", parse_mode=ParseMode.HTML)
    await log_event(context.bot, chat_id, f"✅ {label} разбанен админом {actor(update)}.")


@admin_only
async def cmd_kick(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /kick @юзер [причина]\n" + NO_TARGET)
        return
    uid, label, rest = t
    if await is_protected(context.bot, chat_id, uid):
        await msg.reply_text("Нельзя: это админ или сам бот.")
        return
    try:
        await context.bot.ban_chat_member(chat_id, uid)
        await context.bot.unban_chat_member(chat_id, uid)  # выгнан, но может вернуться по ссылке
    except Exception as e:
        await fail(msg, e)
        return
    text = f"👢 {label} исключён из чата."
    if rest:
        text += f"\nПричина: {html.escape(' '.join(rest))}"
    await msg.reply_text(text, parse_mode=ParseMode.HTML)
    await log_event(context.bot, chat_id, f"{text}\nАдмин: {actor(update)}")


@admin_only
async def cmd_mute(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /mute @юзер [время: 30м, 2ч, 1д, 1н] [причина]\n" + NO_TARGET)
        return
    uid, label, rest = t
    dur, reason = parse_duration(rest)
    dur = dur or DEFAULT_MUTE_SECONDS
    if await is_protected(context.bot, chat_id, uid):
        await msg.reply_text("Нельзя: это админ или сам бот.")
        return
    try:
        await do_mute(context.bot, chat_id, uid, dur)
    except Exception as e:
        await fail(msg, e)
        return
    text = f"🔇 {label} в муте на {fmt_duration(dur)}."
    if reason:
        text += f"\nПричина: {html.escape(reason)}"
    await msg.reply_text(text, parse_mode=ParseMode.HTML)
    await log_event(context.bot, chat_id, f"{text}\nАдмин: {actor(update)}")


@admin_only
async def cmd_unmute(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /unmute @юзер\n" + NO_TARGET)
        return
    uid, label, _ = t
    try:
        await do_unmute(context.bot, chat_id, uid)
    except Exception as e:
        await fail(msg, e)
        return
    await msg.reply_text(f"🔈 {label} снова может писать.", parse_mode=ParseMode.HTML)
    await log_event(context.bot, chat_id, f"🔈 {label} размучен админом {actor(update)}.")


@admin_only
async def cmd_warn(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /warn @юзер [причина]\n" + NO_TARGET)
        return
    uid, label, rest = t
    if await is_protected(context.bot, chat_id, uid):
        await msg.reply_text("Нельзя: это админ или сам бот.")
        return
    reason = html.escape(" ".join(rest).strip()) or "нарушение правил"
    text = await apply_warn(context.bot, chat_id, uid, label, reason)
    await msg.reply_text(text, parse_mode=ParseMode.HTML)
    await log_event(context.bot, chat_id, f"{text}\nАдмин: {actor(update)}")


@admin_only
async def cmd_unwarn(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /unwarn @юзер\n" + NO_TARGET)
        return
    uid, label, _ = t
    n = max(warns.get((chat_id, uid), 0) - 1, 0)
    await storage_set_warns(chat_id, uid, n)
    await msg.reply_text(
        f"✅ У {label} снято предупреждение: {n}/{setting(chat_id, 'warn_limit')}.", parse_mode=ParseMode.HTML
    )


@admin_only
async def cmd_warns(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /warns @юзер\n" + NO_TARGET)
        return
    uid, label, _ = t
    await msg.reply_text(
        f"{label}: предупреждений {warns.get((chat_id, uid), 0)}/{setting(chat_id, 'warn_limit')}.",
        parse_mode=ParseMode.HTML,
    )


# ---------- /free: разрешение на ссылки

@admin_only
async def cmd_allowlink(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/free @юзер — человеку можно отправлять ссылки в этом чате."""
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_keys(update, context)
    if not t:
        await msg.reply_text("Использование: /free @юзер (или ответом на сообщение, или ID)")
        return
    keys, label = t
    ok = await storage_allow_link(chat_id, keys, label)
    text = f"🔗 {label} может отправлять ссылки в этом чате."
    if not ok:
        text += "\n⚠️ Не удалось сохранить в базу."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


@admin_only
async def cmd_denylink(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/unfree @юзер — снова запретить ссылки."""
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_keys(update, context)
    if not t:
        await msg.reply_text("Использование: /unfree @юзер (или ответом на сообщение, или ID)")
        return
    keys, label = t
    ok = await storage_deny_link(chat_id, keys)
    text = f"⛔ {label} больше не может отправлять ссылки."
    if not ok:
        text += "\n⚠️ Не удалось удалить из базы."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


@admin_only
async def cmd_links(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    labels = list(dict.fromkeys(link_allow.get(chat_id, {}).values()))
    if not labels:
        await msg.reply_text("Никому не разрешено. Добавить: /free @юзер")
        return
    lines = [f"{i}. {lb}" for i, lb in enumerate(labels, 1)]
    await msg.reply_text("🔗 Могут отправлять ссылки:\n" + "\n".join(lines), parse_mode=ParseMode.HTML)


@admin_only
async def cmd_antilink(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    arg = context.args[0].lower() if context.args else ""
    if arg in ("on", "вкл", "1", "да"):
        value = True
    elif arg in ("off", "выкл", "0", "нет"):
        value = False
    else:
        state = "включён ✅" if setting(chat_id, "antilink") else "выключен ⛔"
        await msg.reply_text(f"Запрет ссылок: {state}\nИзменить: /antilink on или off (или /settings)")
        return
    ok = await storage_set_setting(chat_id, "antilink", value)
    text = f"Запрет ссылок: {'включён ✅' if value else 'выключен ⛔'}"
    if not ok:
        text += "\n⚠️ Не удалось сохранить в базу."
    await msg.reply_text(text)


# ---------- стоп-слова

@admin_only
async def cmd_addword(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    first = (msg.text or "").split(None, 1)
    word = first[1].strip().lower() if len(first) > 1 else ""
    if not 2 <= len(word) <= 50:
        await msg.reply_text("Использование: /addword слово (от 2 до 50 символов, можно фразу)")
        return
    ok = await storage_add_word(chat_id, word)
    text = f"🤬 Стоп-слово добавлено: «{html.escape(word)}»"
    if not ok:
        text += "\n⚠️ Не удалось сохранить в базу."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


@admin_only
async def cmd_delword(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    first = (msg.text or "").split(None, 1)
    word = first[1].strip().lower() if len(first) > 1 else ""
    if not word or word not in stopwords.get(chat_id, []):
        await msg.reply_text("Такого стоп-слова нет. Список: /words")
        return
    ok = await storage_del_word(chat_id, word)
    text = f"✅ Стоп-слово удалено: «{html.escape(word)}»"
    if not ok:
        text += "\n⚠️ Не удалось удалить из базы."
    await msg.reply_text(text, parse_mode=ParseMode.HTML)


@admin_only
async def cmd_words(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    words = stopwords.get(chat_id, [])
    if not words:
        await msg.reply_text("Стоп-слов нет. Добавить: /addword слово")
        return
    lines = [f"{i}. {html.escape(w)}" for i, w in enumerate(words, 1)]
    await msg.reply_text(
        "🤬 Стоп-слова (сообщение удаляется, автору предупреждение):\n" + "\n".join(lines),
        parse_mode=ParseMode.HTML,
    )


@admin_only
async def cmd_protect(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    await msg.reply_text(
        "🛡 Защита чата\n" + chat_summary(chat_id)
        + "\n\nМенять настройки удобнее в личке: /settings\nАдмины чата и админы бота под защиту не попадают."
    )


@admin_only
async def cmd_who(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/who @юзер — кто это: ID, текущий ник и прошлые (работает и по старому нику)."""
    msg = update.effective_message
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /who @юзер (или ID, или ответом на сообщение)\n" + NO_TARGET)
        return
    uid, label, _ = t
    rec = known_names.get(uid)
    lines = [f"🔎 {label}", f"ID: <code>{uid}</code>"]
    if rec:
        lines.append(f"Сейчас: {fmt_user(rec['username'])} · {html.escape(rec['name'])}")
        if rec["hist"]:
            lines.append("Раньше (до смены):")
            lines += [f"• {html.escape(h)}" for h in rec["hist"]]
        else:
            lines.append("Смен ника бот не замечал.")
    else:
        lines.append("Бот этого человека ещё не видел в чате.")
    await msg.reply_text("\n".join(lines), parse_mode=ParseMode.HTML)


# ---------- теги

def clean_tag(text: str):
    """Тег / должность: до 16 символов, без эмодзи. -> (текст, ошибка)."""
    text = text.strip()
    if len(text) > 16:
        return None, "Максимум 16 символов."
    if EMOJI_RX.search(text):
        return None, "Эмодзи в тегах нельзя."
    return text, None


@admin_only
async def cmd_tag(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/tag @юзер текст — тег обычному участнику (рядом с ником в чате)."""
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    tag, err = clean_tag(" ".join(t[2])) if t else (None, None)
    if not t or not tag or err:
        await msg.reply_text(
            "Использование: /tag @юзер текст (до 16 символов, без эмодзи; можно ответом на сообщение)\n"
            + (err or "") + ("\n" if err else "") + NO_TARGET
        )
        return
    uid, label, _ = t
    try:
        await tg_api("setChatMemberTag", chat_id=chat_id, user_id=uid, tag=tag)
    except Exception as e:
        await msg.reply_text(
            "⚠️ Не получилось поставить тег. Боту нужны права админа с пунктом «Управление тегами»; "
            "тегом помечаются только обычные участники (для админов: /admintag).\n"
            f"Ошибка: {e}"
        )
        return
    await msg.reply_text(f"🏷 {label}: тег «{html.escape(tag)}».", parse_mode=ParseMode.HTML)


@admin_only
async def cmd_untag(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /untag @юзер\n" + NO_TARGET)
        return
    uid, label, _ = t
    try:
        await tg_api("setChatMemberTag", chat_id=chat_id, user_id=uid, tag="")
    except Exception as e:
        await msg.reply_text(f"⚠️ Не получилось снять тег: {e}")
        return
    await msg.reply_text(f"🏷 У {label} тег снят.", parse_mode=ParseMode.HTML)


@admin_only
async def cmd_admintag(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/admintag @юзер текст — должность (тег) админа."""
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    title, err = clean_tag(" ".join(t[2])) if t else (None, None)
    if not t or not title or err:
        await msg.reply_text(
            "Использование: /admintag @юзер текст (до 16 символов, без эмодзи; можно ответом на сообщение)\n"
            + (err or "") + ("\n" if err else "") + NO_TARGET
        )
        return
    uid, label, _ = t
    try:
        await context.bot.set_chat_administrator_custom_title(chat_id, uid, title)
    except Exception as e:
        await msg.reply_text(
            "⚠️ Не получилось. Тег админа ставится только в супергруппах и только админам, "
            "которых назначил сам бот.\n"
            f"Ошибка: {e}"
        )
        return
    await msg.reply_text(f"👑 {label}: тег админа «{html.escape(title)}».", parse_mode=ParseMode.HTML)


@admin_only
async def cmd_unadmintag(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat_id = update.effective_message, update.effective_chat.id
    t = resolve_target(update, context)
    if not t:
        await msg.reply_text("Использование: /unadmintag @юзер\n" + NO_TARGET)
        return
    uid, label, _ = t
    try:
        await context.bot.set_chat_administrator_custom_title(chat_id, uid, "")
    except Exception as e:
        await msg.reply_text(f"⚠️ Не получилось снять тег админа: {e}")
        return
    await msg.reply_text(f"👑 У {label} тег админа снят.", parse_mode=ParseMode.HTML)


# ---------- ночной режим

NIGHT_PRESETS = [("22:00", "06:00"), ("23:00", "07:00"), ("00:00", "08:00"), ("01:00", "09:00")]
TZ_PRESETS = [
    ("Москва", "Europe/Moscow"), ("Киев", "Europe/Kyiv"), ("Минск", "Europe/Minsk"),
    ("Екатеринбург", "Asia/Yekaterinburg"), ("Новосибирск", "Asia/Novosibirsk"),
    ("Владивосток", "Asia/Vladivostok"), ("Алматы", "Asia/Almaty"),
]
NIGHT_TIME_RX = re.compile(r"(\d{1,2}):(\d{2})\s*[-–—]\s*(\d{1,2}):(\d{2})")
OFFSET_RX = re.compile(r"(?:UTC|GMT)?\s*([+-])(\d{1,2})(?::?(\d{2}))?", re.IGNORECASE)


def get_tz(name: str):
    """«Europe/Moscow» или «UTC+3» -> tzinfo (или None, если не понятно)."""
    name = (name or "").strip()
    m = OFFSET_RX.fullmatch(name)
    if m:
        sign = -1 if m.group(1) == "-" else 1
        hours, minutes = int(m.group(2)), int(m.group(3) or 0)
        if hours > 14 or minutes > 59:
            return None
        return timezone(sign * timedelta(hours=hours, minutes=minutes))
    try:
        return ZoneInfo(name)
    except Exception:
        return None


def norm_tz(name: str) -> str:
    m = OFFSET_RX.fullmatch(name.strip())
    if m:
        return f"UTC{m.group(1)}{int(m.group(2))}" + (f":{m.group(3)}" if m.group(3) and m.group(3) != "00" else "")
    return name.strip()


def chat_tz(chat_id: int):
    return (
        get_tz(setting(chat_id, "tz"))
        or get_tz(DEFAULT_TZ)
        or timezone(timedelta(hours=3))
    )


def to_minutes(hhmm: str) -> int:
    h, m = hhmm.split(":")
    return int(h) * 60 + int(m)


def in_night(chat_id: int, now=None) -> bool:
    now = now or datetime.now(timezone.utc)
    local = now.astimezone(chat_tz(chat_id))
    cur = local.hour * 60 + local.minute
    start, end = to_minutes(setting(chat_id, "night_start")), to_minutes(setting(chat_id, "night_end"))
    if start == end:
        return False
    if start < end:
        return start <= cur < end
    return cur >= start or cur < end  # ночь через полночь, например 23:00–07:00


async def night_lock(bot, chat_id: int):
    """Закрывает чат: обычным участникам нельзя писать, админы пишут как обычно."""
    saved = await chat_default_perms(chat_id)
    locked = {
        k: (False if k.startswith("can_send_") or k == "can_add_web_page_previews" else v)
        for k, v in saved.items()
    }
    # сначала запоминаем, как было, чтобы после перезапуска бота вернуть всё обратно
    chat_settings.setdefault(chat_id, {}).update(night_locked=True, night_perms=saved)
    await storage_save_cfg(chat_id)
    try:
        await tg_api("setChatPermissions", chat_id=chat_id, permissions=locked)
    except Exception:
        chat_settings[chat_id].update(night_locked=False, night_perms=None)
        await storage_save_cfg(chat_id)
        raise
    await bot.send_message(
        chat_id, f"🌙 Ночной режим: чат закрыт до {setting(chat_id, 'night_end')}. Админы могут писать."
    )


async def night_unlock(bot, chat_id: int):
    saved = setting(chat_id, "night_perms") or dict(DEFAULT_PERMS)
    await tg_api("setChatPermissions", chat_id=chat_id, permissions=saved)
    chat_settings.setdefault(chat_id, {}).update(night_locked=False, night_perms=None)
    await storage_save_cfg(chat_id)
    await bot.send_message(chat_id, "☀️ Ночной режим закончился — чат снова открыт.")


async def night_check(bot, chat_id: int):
    want = setting(chat_id, "night") and in_night(chat_id)
    locked = setting(chat_id, "night_locked")
    if want and not locked:
        await night_lock(bot, chat_id)
    elif locked and not want:
        await night_unlock(bot, chat_id)


async def night_loop(bot):
    """Каждые 30 секунд проверяет, не пора ли закрыть или открыть чаты."""
    while True:
        for chat_id in list(allowed_chats):
            if not (setting(chat_id, "night") or setting(chat_id, "night_locked")):
                continue
            if time.monotonic() < night_retry_at.get(chat_id, 0):
                continue
            try:
                await night_check(bot, chat_id)
            except Exception as e:
                log.warning("ночной режим в чате %s: %s", chat_id, e)
                night_retry_at[chat_id] = time.monotonic() + 600  # не долбим API, повтор через 10 минут
                try:
                    await bot.send_message(
                        chat_id,
                        "⚠️ Ночной режим не сработал. Боту нужны права админа «Блокировать пользователей» "
                        "(менять права чата).",
                    )
                except Exception:
                    pass
        await asyncio.sleep(30)


# ---------- настройки в личке (/settings)

def btn(text: str, data: str):
    return InlineKeyboardButton(text, callback_data=data)


def onoff(b) -> str:
    return "вкл ✅" if b else "выкл ⛔"


def cfg_title(chat_id: int) -> str:
    return html.escape(allowed_chats.get(chat_id, str(chat_id)))


def mark(b) -> str:
    return "✅" if b else "⛔"


def footer(c: int, back=None) -> list:
    """Нижний ряд кнопок: «Назад» (если есть куда) и «Закрыть»."""
    row = []
    if back:
        row.append(btn("◀️ Назад", f"cfg:{c}:{back}"))
    row.append(btn("✅ Закрыть", f"cfg:{c}:close"))
    return row


def chat_summary(chat_id: int) -> str:
    s = lambda n: setting(chat_id, n)
    people = len(set(link_allow.get(chat_id, {}).values()))
    extra = [
        name for name, on in (
            ("приветствие", s("welcome_on")), ("прощание", s("bye_on")), ("правила", bool(s("rules_text"))),
            ("капча", s("captcha")), ("медиа", bool(s("media_block"))), ("алфавиты", bool(s("alpha_block"))),
            ("длина", bool(s("maxlen"))), ("повторы", bool(s("repeat"))), ("@admin", s("call_admin")),
            ("одобрение", s("join_mode")), ("служебные", s("del_service")), ("бот-страж", s("bot_guard")),
            ("каналы", s("no_channels")), ("журнал", bool(s("log_chat"))), ("антиспам", s("antispam")), ("повтор. сообщение", s("rm_on")),
        ) if on
    ]
    return (
        f"🔗 Запрет ссылок: {onoff(s('antilink'))} (разрешено людям: {people})\n"
        f"🌙 Ночной режим: {onoff(s('night'))} ({s('night_start')}–{s('night_end')}, {html.escape(str(s('tz')))})\n"
        f"⚠️ Предупреждения: {s('warn_limit')} → мут на {fmt_duration(s('warn_mute_h') * 3600)}\n"
        f"🔤 Запрещённых слов: {len(stopwords.get(chat_id, []))}\n"
        f"🔄 Смена ника: {onoff(s('nickwatch'))}\n"
        f"🧩 Ещё включено: {', '.join(extra) if extra else 'ничего'}"
    )


def main_menu(chat_id: int):
    c = chat_id
    s = lambda n: setting(c, n)
    text = (
        f"⚙️ <b>Группа: {cfg_title(c)}</b>\n\n{chat_summary(c)}\n\n"
        "Выберите один из параметров, который вы хотите изменить."
    )
    media_n, alpha_n = len(s("media_block")), len(s("alpha_block"))
    rows = [
        [btn("📜 Правила", f"cfg:{c}:rl"), btn(f"🔗 Ссылки {mark(s('antilink'))}", f"cfg:{c}:lk")],
        [btn(f"💬 Приветствие {mark(s('welcome_on'))}", f"cfg:{c}:wc"), btn(f"👋 Прощание {mark(s('bye_on'))}", f"cfg:{c}:bw")],
        [btn(f"🧠 Капча {mark(s('captcha'))}", f"cfg:{c}:cp"), btn("📸 Медиа" + (f" ({media_n})" if media_n else ""), f"cfg:{c}:md")],
        [btn("🔤 Запрещённые слова", f"cfg:{c}:wd"), btn("🔠 Алфавиты" + (f" ({alpha_n})" if alpha_n else ""), f"cfg:{c}:ab")],
        [btn("⚠️ Предупреждения", f"cfg:{c}:wm"), btn(f"🌙 Ночной режим {mark(s('night'))}", f"cfg:{c}:nm")],
        [btn("🔓 Разрешения", f"cfg:{c}:fr"), btn("👥 Пользователи", f"cfg:{c}:um")],
        [btn(f"🔄 Смена ника {mark(s('nickwatch'))}", f"cfg:{c}:nk"), btn("💬 Другой чат", "cfg:0:chats")],
        [btn("✅ Закрыть", f"cfg:{c}:close"), btn("▶️ Другие", f"cfg:{c}:more")],
    ]
    return text, InlineKeyboardMarkup(rows)


def more_menu(chat_id: int):
    c = chat_id
    s = lambda n: setting(c, n)
    rows = [
        [btn("📏 Длина сообщения", f"cfg:{c}:ml"), btn("👯 Дубли", f"cfg:{c}:rp")],
        [btn(f"🆘 @Admin {mark(s('call_admin'))}", f"cfg:{c}:ca"), btn(f"📨 Режим одобрения {mark(s('join_mode'))}", f"cfg:{c}:jm")],
        [btn(f"🗑 Служебные {mark(s('del_service'))}", f"cfg:{c}:sv"), btn(f"🕵️ Бот-страж {mark(s('bot_guard'))}", f"cfg:{c}:bg")],
        [btn(f"📣 Каналы {mark(s('no_channels'))}", f"cfg:{c}:nc"), btn("📋 Канал событий", f"cfg:{c}:lg")],
        [btn(f"🧨 Антиспам {mark(s('antispam'))}", f"cfg:{c}:as"), btn("💾 Резервная копия", f"cfg:{c}:bk")],
        [btn(f"🔁 Повтор. сообщение {mark(s('rm_on'))}", f"cfg:{c}:rc")],
        [btn("📖 Команды", f"cfg:{c}:cm"), btn("🏷 Теги", f"cfg:{c}:tgs")],
        footer(c, "menu"),
    ]
    return f"▶️ <b>Другие параметры: {cfg_title(c)}</b>\n\nВыберите один из параметров.", InlineKeyboardMarkup(rows)


def links_menu(chat_id: int):
    c = chat_id
    on = setting(c, "antilink")
    people = len(set(link_allow.get(c, {}).values()))
    text = (
        f"🔗 <b>Ссылки</b>\nЗапрет ссылок: {onoff(on)}\n\n"
        "Сообщения со ссылками (http, www, t.me, ссылки в тексте и подписях) удаляются, автор получает "
        "предупреждение. Админы и люди из списка «Разрешения» могут отправлять ссылки.\n"
        f"Разрешено людям: {people}"
    )
    rows = [
        [btn(f"Запрет ссылок: {onoff(on)}", f"cfg:{c}:al")],
        [btn("🔓 Разрешения", f"cfg:{c}:fr")],
        footer(c, "menu"),
    ]
    return text, InlineKeyboardMarkup(rows)


def night_menu(chat_id: int):
    c = chat_id
    on, locked = setting(c, "night"), setting(c, "night_locked")
    text = (
        f"🌙 <b>Ночной режим</b>\nСейчас: {onoff(on)}\n"
        f"Время: {setting(c, 'night_start')}–{setting(c, 'night_end')} ({html.escape(str(setting(c, 'tz')))})\n"
        f"Чат сейчас: {'закрыт 🔒' if locked else 'открыт'}\n\n"
        "В ночное время обычным участникам нельзя писать, админы пишут как обычно. "
        "Утром бот возвращает права чата как были.\nБоту нужно право админа «Блокировать пользователей»."
    )
    rows = [
        [btn(f"Ночной режим: {onoff(on)}", f"cfg:{c}:nt")],
        [btn("🕒 Время ночи", f"cfg:{c}:ntm"), btn("🌍 Часовой пояс", f"cfg:{c}:tzm")],
        footer(c, "menu"),
    ]
    return text, InlineKeyboardMarkup(rows)


def night_time_menu(chat_id: int):
    cur = (setting(chat_id, "night_start"), setting(chat_id, "night_end"))
    rows = []
    for i, (a, b) in enumerate(NIGHT_PRESETS):
        rows.append([btn(("✓ " if (a, b) == cur else "") + f"{a} – {b}", f"cfg:{chat_id}:nts:{i}")])
    rows.append([btn("✏️ Своё время", f"cfg:{chat_id}:ntc")])
    rows.append(footer(chat_id, "nm"))
    text = (
        f"🕒 <b>Время ночного режима</b>\nСейчас: {cur[0]}–{cur[1]} ({html.escape(str(setting(chat_id, 'tz')))})"
    )
    return text, InlineKeyboardMarkup(rows)


def tz_menu(chat_id: int):
    cur = setting(chat_id, "tz")
    rows = []
    for i in range(0, len(TZ_PRESETS), 2):
        row = []
        for j in (i, i + 1):
            if j < len(TZ_PRESETS):
                name, tz = TZ_PRESETS[j]
                row.append(btn(("✓ " if tz == cur else "") + name, f"cfg:{chat_id}:tz:{j}"))
        rows.append(row)
    rows.append([btn("✏️ Свой пояс", f"cfg:{chat_id}:tzc")])
    rows.append(footer(chat_id, "nm"))
    return f"🌍 <b>Часовой пояс</b>\nСейчас: {html.escape(str(cur))}", InlineKeyboardMarkup(rows)


def warn_menu(chat_id: int):
    lim, hrs = setting(chat_id, "warn_limit"), setting(chat_id, "warn_mute_h")
    limits = [btn(("✓ " if n == lim else "") + str(n), f"cfg:{chat_id}:wl:{n}") for n in (2, 3, 5)]
    mutes = [btn(("✓ " if h == hrs else "") + fmt_duration(h * 3600), f"cfg:{chat_id}:wh:{h}") for h in (1, 6, 24, 72)]
    rows = [limits, mutes, footer(chat_id, "menu")]
    text = (
        "⚠️ <b>Предупреждения</b>\n"
        f"Сколько предупреждений до мута: {lim}\nНа сколько мут: {fmt_duration(hrs * 3600)}\n\n"
        "Первая строка кнопок — лимит, вторая — длительность мута."
    )
    return text, InlineKeyboardMarkup(rows)


def words_menu(chat_id: int):
    words = stopwords.get(chat_id, [])
    rows = [[btn(f"❌ {w[:30]}", f"cfg:{chat_id}:dw:{i}")] for i, w in enumerate(words[:30])]
    rows.append([btn("➕ Добавить слово", f"cfg:{chat_id}:aw")])
    rows.append(footer(chat_id, "menu"))
    text = "🔤 <b>Запрещённые слова</b>\n" + (
        "Нажмите на слово, чтобы удалить.\n" if words else "Пока пусто.\n"
    ) + "Сообщение с таким словом удаляется, автор получает предупреждение."
    return text, InlineKeyboardMarkup(rows)


def free_labels(chat_id: int) -> list:
    return list(dict.fromkeys(link_allow.get(chat_id, {}).values()))


def free_menu(chat_id: int):
    labels = free_labels(chat_id)
    rows = [[btn(f"❌ {re.sub('<[^>]+>', '', lb)[:30]}", f"cfg:{chat_id}:uf:{i}")] for i, lb in enumerate(labels[:30])]
    rows.append(footer(chat_id, "menu"))
    text = "🔓 <b>Разрешения: кому можно ссылки</b>\n" + (
        "Нажмите на человека, чтобы убрать разрешение." if labels else "Пока никому."
    ) + "\nДобавить: в чате команда /free @юзер (или ответом на сообщение)."
    return text, InlineKeyboardMarkup(rows)


def warned_users(chat_id: int) -> list:
    items = [(uid, n) for (cid, uid), n in warns.items() if cid == chat_id and n > 0]
    items.sort(key=lambda x: (-x[1], x[0]))
    return items[:20]


def user_name(uid: int) -> str:
    for name, i in seen_users.items():
        if i == uid:
            return "@" + name
    return str(uid)


def users_menu(chat_id: int):
    items = warned_users(chat_id)
    lim = setting(chat_id, "warn_limit")
    rows = [[btn(f"❌ {user_name(uid)} — {n}/{lim}", f"cfg:{chat_id}:uw:{i}")] for i, (uid, n) in enumerate(items)]
    rows.append(footer(chat_id, "menu"))
    text = (
        "👥 <b>Пользователи</b>\n"
        + ("С предупреждениями (нажмите, чтобы снять все):" if items else "Сейчас ни у кого нет предупреждений.")
        + "\n\nБан, мут и предупреждения выдаются в чате командами (ответом на сообщение или @юзер): "
        "/ban, /unban, /kick, /mute, /unmute, /warn, /unwarn, /warns."
    )
    return text, InlineKeyboardMarkup(rows)


def commands_menu(chat_id: int):
    text = (
        "📖 <b>Команды защитника</b> (админы чата, в группе)\n\n"
        "🔓 /free @юзер — разрешить ссылки, /unfree — запретить, /links — список\n"
        "🚫 /ban, /unban, /kick @юзер [время] [причина]\n"
        "🔇 /mute @юзер [30м, 2ч, 1д, 1н], /unmute\n"
        "⚠️ /warn, /unwarn, /warns @юзер\n"
        "🔤 /addword, /delword, /words\n"
        "🏷 /tag, /untag, /admintag, /unadmintag\n"
        "🔎 /who @юзер — кто это: ID и прошлые ники\n"
        "💾 /backup — копия настроек чата (придёт в личку), /restore — восстановить (ответом на файл)\n"
        "🗑 /delplayer @юзер или номер — убрать человека из списка игры\n"
        "📜 /rules — правила чата (для всех), 🆘 /report — позвать админов (если включено)\n"
        "⚙️ /settings — это меню\n\n"
        "@юзер работает, если бот уже видел сообщения человека; иначе ответьте командой на его сообщение или укажите ID."
    )
    return text, InlineKeyboardMarkup([footer(chat_id, "more")])


def tags_menu(chat_id: int):
    text = (
        "🏷 <b>Теги и должности</b>\n\n"
        "/tag @юзер текст — тег обычному участнику, /untag — снять. Боту нужно право админа «Управление тегами».\n"
        "/admintag @юзер текст — должность админа, /unadmintag — снять. Работает только в супергруппах и только "
        "для админов, которых назначил сам бот.\n\n"
        "Текст до 16 символов, без эмодзи. Можно ответом на сообщение."
    )
    return text, InlineKeyboardMarkup([footer(chat_id, "more")])


# ---------- новые разделы настроек

SIMPLE_TOGGLES = {
    "ca": ("call_admin", "🆘 @Admin",
           "Если участник напишет @admin (или ответит командой /report), бот упомянет всех админов чата и даст "
           "ссылку на сообщение. Не чаще раза в минуту."),
    "jm": ("join_mode", "📨 Режим одобрения",
           "Для чатов, куда вступают по заявке. Бот присылает заявку админам (в канал событий, если он подключён, "
           "иначе в чат) с кнопками «Принять» и «Отклонить». Люди из чёрного списка отклоняются автоматически.\n"
           "Боту нужно право «Приглашать пользователей»."),
    "sv": ("del_service", "🗑 Удаление служебных сообщений",
           "Бот удаляет служебные сообщения «вступил» и «вышел» (нужно право «Удалять сообщения»)."),
    "bg": ("bot_guard", "🕵️ Бот-страж",
           "Если бота в чат добавит не админ, бот-страж его исключит."),
    "nc": ("no_channels", "📣 Управление каналами",
           "Удаляет сообщения, отправленные от имени каналов (кроме привязанного к чату канала)."),
    "as": ("antispam", "🧨 Антиспам",
           f"Удаляет сообщение, где {SPAM_MENTIONS}+ упоминаний (@ник), {SPAM_LINKS}+ ссылок или {SPAM_TAGS}+ хэштегов. "
           "Типичный признак рекламной рассылки. Админы не ограничиваются, а люди из «Разрешений» не считаются за ссылки."),
}
MAXLEN_PRESETS = [0, 300, 500, 1000, 2000]
REPEAT_PRESETS = [0, 2, 3]
CAPTCHA_MINUTES = [1, 3, 5, 10]
WELCOME_DEL = [(0, "не удалять"), (60, "через 1 мин"), (300, "через 5 мин")]


def kb_rows(rows) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(rows)


def simple_menu(chat_id: int, act: str):
    key, title, desc = SIMPLE_TOGGLES[act]
    on = setting(chat_id, key)
    rows = [[btn(f"{title}: {onoff(on)}", f"cfg:{chat_id}:t_{act}")], footer(chat_id, "more")]
    return f"{title}\nСейчас: {onoff(on)}\n\n{desc}", kb_rows(rows)


def rules_menu(chat_id: int):
    c, t = chat_id, setting(chat_id, "rules_text")
    text = "📜 <b>Правила</b>\n\n" + (html.escape(t[:900]) if t else "Правила не заданы.") + \
        "\n\nУчастники видят их по команде /rules."
    rows = [[btn("✏️ Изменить текст", f"cfg:{c}:rle")]]
    if t:
        rows.append([btn("🗑 Очистить", f"cfg:{c}:rlc")])
    rows.append(footer(c, "menu"))
    return text, kb_rows(rows)


TPL_MEDIA_TYPES = ("photo", "animation", "video", "document", "sticker")
TPL_ACT = {"welcome": "wc", "bye": "bw", "rm": "rc"}  # какое сообщение -> код действия в меню
TPL_BY_ACT = {v: k for k, v in TPL_ACT.items()}
TPL_TITLES = {"welcome": "💬 Приветствие", "bye": "👋 Прощание", "rm": "🔁 Повторяющееся сообщение"}
RM_INTERVALS = (15, 30, 60, 180, 360, 720, 1440)  # минуты между повторами
BUTTONS_HELP = (
    "🔠 Отправьте URL-кнопки.\n"
    "Каждая строка — один ряд. Формат: <code>Название - https://адрес</code>\n"
    "Несколько кнопок в одном ряду разделяйте <code>&amp;&amp;</code>:\n"
    "<code>Сайт - https://example.com &amp;&amp; Канал - https://t.me/name</code>\n"
    "Не больше 8 рядов и 3 кнопок в ряду."
)


def norm_url(u: str):
    u = u.strip()
    if re.fullmatch(r"(?:https?|tg)://\S+", u, re.IGNORECASE):
        return u
    if re.fullmatch(r"(?:t|telegram)\.me/\S+", u, re.IGNORECASE):
        return "https://" + u
    if re.fullmatch(r"[\w-]+(?:\.[\w-]+)+(?:/\S*)?", u):
        return "https://" + u
    if u.startswith("@") and re.fullmatch(r"@\w{4,32}", u):
        return "https://t.me/" + u[1:]
    return None


def parse_buttons(text: str):
    """Строки «Название - ссылка», в одном ряду через «&&». -> (ряды, None) или (None, текст ошибки)."""
    rows = []
    for line in text.strip().splitlines():
        line = line.strip()
        if not line:
            continue
        row = []
        for part in line.split("&&"):
            part = part.strip()
            m = re.fullmatch(r"(.{1,40}?)\s+[-–—]\s+(\S+)", part)
            if not m:
                return None, f"Не понял «{part[:40]}». Формат: Название - https://адрес"
            url = norm_url(m.group(2))
            if not url:
                return None, f"Некорректная ссылка: {m.group(2)[:60]}"
            row.append({"t": m.group(1).strip(), "u": url})
        if len(row) > 3:
            return None, "В одном ряду не больше 3 кнопок."
        rows.append(row)
    if not rows:
        return None, "Нет ни одной кнопки."
    if len(rows) > 8:
        return None, "Не больше 8 рядов кнопок."
    return rows, None


def buttons_markup(rows):
    if not rows:
        return None
    return InlineKeyboardMarkup(
        [[InlineKeyboardButton(b["t"], url=b["u"]) for b in row] for row in rows]
    )


def tpl_text_for(chat_id: int, kind: str, user) -> str:
    raw = setting(chat_id, f"{kind}_text") or ""
    if user is None:  # сообщение без адресата (повторяющееся): подставляется только {чат}
        s = html.escape(raw).replace("{чат}", cfg_title(chat_id))
        return re.sub(r"\{(?:имя|ник|id)\}", "", s)
    return fill_template(raw, user, chat_id)


CAPTION_TYPES = ("photo", "animation", "video", "document")  # у этих типов может быть подпись
ABOVE_TYPES = ("photo", "animation", "video")  # у этих подпись можно поставить над медиа


async def send_media(bot, dest, media: dict, **kw):
    method = {
        "photo": bot.send_photo, "animation": bot.send_animation,
        "video": bot.send_video, "document": bot.send_document, "sticker": bot.send_sticker,
    }[media["type"]]
    return await method(dest, **{media["type"]: media["file_id"]}, **kw)


def parse_topic(text: str):
    """Тема форума по ссылке на тему/сообщение в ней или по номеру. -> (номер темы или None=общая, ошибка)."""
    t = text.strip()
    if t.lower() in ("общая", "общий", "general", "0", "нет", "сбросить"):
        return None, None
    m = re.search(r"t\.me/(?:c/\d+|[A-Za-z]\w{3,})/(\d+)/(\d+)", t)  # сообщение внутри темы: …/тема/сообщение
    if m:
        return int(m.group(1)), None
    m = re.search(r"t\.me/(?:c/\d+|[A-Za-z]\w{3,})/(\d+)(?:[?\s]|$)", t)  # ссылка на саму тему
    if m:
        return int(m.group(1)), None
    if re.fullmatch(r"\d{1,10}", t):
        return int(t), None
    return None, "Не понял. Пришлите ссылку на тему или на любое сообщение в ней (или номер темы, или «общая»)."


async def send_template(bot, chat_id: int, kind: str, user, to=None, thread=None):
    """Отправляет сообщение-шаблон (текст + медиа + URL-кнопки). Возвращает отправленное сообщение или None."""
    dest = to if to is not None else chat_id
    if to is None and setting(chat_id, f"{kind}_thread"):
        thread = setting(chat_id, f"{kind}_thread")  # тема, выбранная в настройках
    below = bool(setting(chat_id, f"{kind}_below"))  # «медиа под текстом»
    text = tpl_text_for(chat_id, kind, user)
    media = setting(chat_id, f"{kind}_media")
    markup = buttons_markup(setting(chat_id, f"{kind}_buttons") or [])
    if not text and not media:
        return None

    async def go(th):
        if media:
            mt = media["type"]
            if mt in CAPTION_TYPES and len(text) <= 1000:  # подпись к медиа ограничена 1024 символами
                kw = dict(caption=text or None, parse_mode=ParseMode.HTML, reply_markup=markup, message_thread_id=th)
                if below and text and mt in ABOVE_TYPES:
                    kw["show_caption_above_media"] = True
                return await send_media(bot, dest, media, **kw)
            if not text:  # только медиа (например, стикер): кнопки идут с ним
                return await send_media(bot, dest, media, reply_markup=markup, message_thread_id=th)
            if below:  # стикер или длинный текст, медиа под текстом
                m = await bot.send_message(dest, text, parse_mode=ParseMode.HTML, reply_markup=markup, message_thread_id=th)
                await send_media(bot, dest, media, message_thread_id=th)
                return m
            await send_media(bot, dest, media, message_thread_id=th)
        return await bot.send_message(dest, text, parse_mode=ParseMode.HTML, reply_markup=markup, message_thread_id=th)

    try:
        return await go(thread)
    except Exception as e:
        if thread and "thread" in str(e).lower():  # выбранной темы нет — публикуем в общей
            log.warning("тема %s не найдена, отправляю без темы: %s", thread, e)
            return await go(None)
        raise


async def preview_template(bot, chat_id: int, kind: str, what: str, user):
    """Просмотр частей шаблона в личке. -> (получилось, подпись для всплывающего ответа)."""
    text = tpl_text_for(chat_id, kind, user)
    media = setting(chat_id, f"{kind}_media")
    rows = setting(chat_id, f"{kind}_buttons") or []
    try:
        if what == "pf":
            m = await send_template(bot, chat_id, kind, user, to=user.id)
            return (True, "Отправил в личку ⬇️") if m else (False, "Сообщение пустое: добавьте текст или медиа.")
        if what == "pt":
            if not text:
                return False, "Текст не задан."
            await bot.send_message(user.id, text, parse_mode=ParseMode.HTML)
        elif what == "pm":
            if not media:
                return False, "Медиа не задано."
            await send_media(bot, user.id, media)
        elif what == "pb":
            if not rows:
                return False, "URL-кнопок нет."
            await bot.send_message(user.id, "Так выглядят кнопки:", reply_markup=buttons_markup(rows))
        return True, "Отправил в личку ⬇️"
    except Exception as e:
        log.warning("не удалось отправить просмотр: %s", e)
        return False, "Не получилось отправить. Откройте бота в личке и нажмите Start."


def tpl_page(chat_id: int, kind: str):
    """Общая часть страницы настройки сообщения: статус и кнопки «Текст / Медиа / URL-кнопки» с просмотром."""
    c, act, title = chat_id, TPL_ACT[kind], TPL_TITLES[kind]
    on = setting(c, f"{kind}_on")
    has_t, has_m, has_b = (bool(setting(c, f"{kind}_text")), bool(setting(c, f"{kind}_media")),
                           bool(setting(c, f"{kind}_buttons")))
    below, th = bool(setting(c, f"{kind}_below")), setting(c, f"{kind}_thread")
    text = (
        f"<b>{title}</b>\nСейчас: {onoff(on)}\n\n"
        f"📄 Текст {mark(has_t)}\n📸 Медиа {mark(has_m)}\n🔠 URL-кнопки {mark(has_b)}\n"
        f"🖼 Медиа под текстом {mark(below)}\n🗂 Тема: {f'№{th}' if th else 'как есть (общая или та, где человек зашёл)'}\n\n"
        + html.escape(setting(c, f"{kind}_text") or "") + "\n\n"
        "В тексте можно использовать: {имя} {ник} {чат} {id}"
    )
    rows = [
        [btn(f"{title}: {onoff(on)}", f"cfg:{c}:{act}t")],
        [btn("📄 Текст", f"cfg:{c}:{act}e"), btn("👀 Просмотр", f"cfg:{c}:{act}pt")],
        [btn("📸 Медиа", f"cfg:{c}:{act}m"), btn("👀 Просмотр", f"cfg:{c}:{act}pm")],
        [btn("🔠 URL-кнопки", f"cfg:{c}:{act}b"), btn("👀 Просмотр", f"cfg:{c}:{act}pb")],
        [btn(f"🖼 Медиа под текстом {mark(below)}", f"cfg:{c}:{act}u")],
        [btn("🗑 Убрать медиа", f"cfg:{c}:{act}dm"), btn("🗑 Убрать кнопки", f"cfg:{c}:{act}db")],
        [btn("👀 Полный предпросмотр", f"cfg:{c}:{act}pf")],
        [btn("🗂 Выбрать тему", f"cfg:{c}:{act}th")],
    ]
    return text, rows


def greet_menu(chat_id: int, kind: str):
    c = chat_id
    text, rows = tpl_page(c, kind)
    if kind == "welcome":
        text += "\nЕсли включена капча, приветствие отправляется после её прохождения."
        cur = setting(c, "welcome_del")
        rows.append([btn(("✓ " if v == cur else "") + name, f"cfg:{c}:wcd:{v}") for v, name in WELCOME_DEL])
        text += "\nУдалять приветствие: " + dict(WELCOME_DEL).get(cur, str(cur))
    rows.append(footer(c, "menu"))
    return text, kb_rows(rows)


def rc_menu(chat_id: int):
    """Повторяющееся сообщение: бот сам публикует его в чате с заданным интервалом."""
    c = chat_id
    text, rows = tpl_page(c, "rm")
    cur, dele = setting(c, "rm_every"), setting(c, "rm_del")
    text += (
        f"\n\nИнтервал: каждые {fmt_duration(cur * 60)}\n"
        f"Удалять предыдущее при новой публикации: {onoff(dele)}\n"
        "В ночной режим (когда чат закрыт) сообщение не публикуется."
    )
    if not (setting(c, "rm_text") or setting(c, "rm_media")):
        text += "\n\n⚠️ Добавьте текст или медиа, иначе публиковать нечего."
    btns = [btn(("✓ " if m == cur else "") + fmt_duration(m * 60), f"cfg:{c}:rcs:{m}") for m in RM_INTERVALS]
    rows.append(btns[:4])
    rows.append(btns[4:])
    rows.append([btn(f"🗑 Удалять предыдущее: {mark(dele)}", f"cfg:{c}:rcx")])
    rows.append([btn("📤 Опубликовать сейчас", f"cfg:{c}:rcn")])
    rows.append(footer(c, "more"))
    return text, kb_rows(rows)


rm_retry_at: dict[int, float] = {}


async def rm_send(bot, chat_id: int) -> bool:
    """Публикует повторяющееся сообщение (и удаляет прошлую публикацию, если так настроено)."""
    if not (setting(chat_id, "rm_text") or setting(chat_id, "rm_media")):
        return False
    old = setting(chat_id, "rm_last_msg")
    if setting(chat_id, "rm_del") and old:
        try:
            await bot.delete_message(chat_id, old)
        except Exception:
            pass
    m = await send_template(bot, chat_id, "rm", None)
    if not m:
        return False
    chat_settings.setdefault(chat_id, {}).update(rm_last=time.time(), rm_last_msg=m.message_id)
    await storage_save_cfg(chat_id)
    return True


async def rm_loop(bot):
    """Каждые 30 секунд смотрит, не пора ли опубликовать повторяющееся сообщение."""
    while True:
        await asyncio.sleep(30)
        now = time.time()
        for chat_id in list(allowed_chats):
            if not setting(chat_id, "rm_on") or setting(chat_id, "night_locked"):
                continue
            if now < rm_retry_at.get(chat_id, 0):
                continue
            if now - (setting(chat_id, "rm_last") or 0) < setting(chat_id, "rm_every") * 60:
                continue
            try:
                await rm_send(bot, chat_id)
            except Exception as e:
                log.warning("повторяющееся сообщение в чате %s: %s", chat_id, e)
                rm_retry_at[chat_id] = now + 1800  # не долбим API: повтор через 30 минут


async def on_private_media(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Админ прислал в личке медиа для приветствия, прощания или повторяющегося сообщения."""
    msg, user = update.effective_message, update.effective_user
    st = dm_input.get(user.id)
    if not st or not st["action"].endswith("_media"):
        return
    if time.monotonic() - st["ts"] > 600:
        dm_input.pop(user.id, None)
        return
    chat_id, action = st["chat_id"], st["action"]
    if not await can_manage(context.bot, chat_id, user):
        dm_input.pop(user.id, None)
        return
    content = extract_content(msg)
    if not content or content[0] not in TPL_MEDIA_TYPES:
        await msg.reply_text("Нужно фото, гифка, видео, файл или стикер. Попробуйте ещё раз или напишите «отмена».")
        return
    await storage_set_setting(chat_id, action, {"type": content[0], "file_id": content[1]})
    dm_input.pop(user.id, None)
    mtext, markup = VIEW_AFTER_INPUT.get(action, welcome_menu)(chat_id)
    await msg.reply_text("✅ Медиа сохранено.\n\n" + mtext, parse_mode=ParseMode.HTML, reply_markup=markup)


def welcome_menu(chat_id: int):
    return greet_menu(chat_id, "welcome")


def bye_menu(chat_id: int):
    return greet_menu(chat_id, "bye")


def captcha_menu(chat_id: int):
    c, on, cur = chat_id, setting(chat_id, "captcha"), setting(chat_id, "captcha_min")
    text = (
        f"🧠 <b>Капча</b>\nСейчас: {onoff(on)}\n\n"
        "Новичок получает мут и кнопку «Я не бот». Не нажал за отведённое время — исключается "
        "(вернуться по ссылке может). Админы капчу не проходят.\n"
        "Боту нужно право «Блокировать пользователей». Если права нет, капча пропускается."
    )
    rows = [
        [btn(f"Капча: {onoff(on)}", f"cfg:{c}:cpt")],
        [btn(("✓ " if m == cur else "") + f"{m} мин", f"cfg:{c}:cpm:{m}") for m in CAPTCHA_MINUTES],
        footer(c, "menu"),
    ]
    return text, kb_rows(rows)


def media_menu(chat_id: int):
    c, blocked = chat_id, set(setting(chat_id, "media_block"))
    rows, row = [], []
    for i, (k, name) in enumerate(MEDIA_KINDS):
        row.append(btn(("⛔ " if k in blocked else "✅ ") + name, f"cfg:{c}:mdt:{i}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append(footer(c, "menu"))
    text = (
        "📸 <b>Медиа</b>\n⛔ — запрещено (сообщение удаляется), ✅ — разрешено.\n"
        "Админы не ограничиваются. Нужно право «Удалять сообщения»."
    )
    return text, kb_rows(rows)


def alpha_menu(chat_id: int):
    c, blocked = chat_id, set(setting(chat_id, "alpha_block"))
    rows, row = [], []
    for i, k in enumerate(ALPHA_KEYS):
        row.append(btn(("⛔ " if k in blocked else "✅ ") + ALPHABETS[k][0], f"cfg:{c}:abt:{i}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append(footer(c, "menu"))
    text = (
        "🔠 <b>Алфавиты</b>\n⛔ — сообщения с буквами этого алфавита удаляются, ✅ — разрешены.\n"
        "Полезно против спама на арабском, китайском и т. п."
    )
    return text, kb_rows(rows)


def maxlen_menu(chat_id: int):
    c, cur = chat_id, setting(chat_id, "maxlen")
    rows = [[btn(("✓ " if v == cur else "") + ("выкл" if v == 0 else str(v)), f"cfg:{c}:mls:{v}") for v in MAXLEN_PRESETS],
            footer(c, "more")]
    text = (
        f"📏 <b>Длина сообщения</b>\nМаксимум символов: {cur or 'без ограничений'}\n\n"
        "Более длинные сообщения удаляются (админы не ограничиваются)."
    )
    return text, kb_rows(rows)


def repeat_menu(chat_id: int):
    c, cur = chat_id, setting(chat_id, "repeat")
    rows = [[btn(("✓ " if v == cur else "") + ("выкл" if v == 0 else f"{v} раза"), f"cfg:{c}:rps:{v}") for v in REPEAT_PRESETS],
            footer(c, "more")]
    text = (
        f"🔁 <b>Повторяющиеся сообщения</b>\nУдалять, если один человек отправил одно и то же {cur or '—'}"
        f"{' раза' if cur else ''} за {REPEAT_WINDOW // 60} мин.\n\nАдмины не ограничиваются."
    )
    return text, kb_rows(rows)


def log_menu(chat_id: int):
    c, target = chat_id, setting(chat_id, "log_chat")
    text = (
        "📋 <b>Канал событий</b>\n"
        + (f"Подключён: <code>{target}</code>" if target else "Не подключён.")
        + "\n\nСюда бот пишет баны, муты, предупреждения, удалённые сообщения, исключения по капче и заявки. "
        "Добавьте бота админом в канал или группу и пришлите её ID (или @username)."
    )
    rows = [[btn("✏️ Указать чат", f"cfg:{c}:lge")]]
    if target:
        rows.append([btn("🚫 Отключить", f"cfg:{c}:lgc")])
    rows.append(footer(c, "more"))
    return text, kb_rows(rows)


def ask_input(chat_id: int, user_id: int, action: str, prompt: str, back: str):
    dm_input[user_id] = {"chat_id": chat_id, "action": action, "ts": time.monotonic()}
    return prompt + "\n(или «отмена»)", back


async def cfg_extra(chat_id: int, action: str, arg, user):
    """Новые разделы меню. -> функция-страница, кортеж (текст вопроса, куда «назад») или None."""
    c = chat_id

    async def flip(key):
        await storage_set_setting(c, key, not setting(c, key))

    async def put(key, value):
        await storage_set_setting(c, key, value)

    if action == "bk":
        return backup_menu
    if action == "rl":
        return rules_menu
    if action == "rle":
        return ask_input(c, user.id, "rules_text", "✏️ Отправьте текст правил одним сообщением.", "rl")
    if action == "rlc":
        await put("rules_text", "")
        return rules_menu
    for act, kind, view in (("wc", "welcome", welcome_menu), ("bw", "bye", bye_menu), ("rc", "rm", rc_menu)):
        if action == act:
            return view
        if action == act + "t":
            await flip(f"{kind}_on")
            if kind == "rm" and setting(c, "rm_on"):  # первая публикация — через один интервал
                await put("rm_last", time.time())
            return view
        if action == act + "e":
            return ask_input(
                c, user.id, f"{kind}_text",
                "✏️ Отправьте новый текст. Можно использовать {имя} {ник} {чат} {id}.", act,
            )
        if action == act + "m":
            return ask_input(c, user.id, f"{kind}_media", "📸 Отправьте фото, гифку, видео, файл или стикер.", act)
        if action == act + "b":
            return ask_input(c, user.id, f"{kind}_buttons", BUTTONS_HELP, act)
        if action == act + "u":
            await flip(f"{kind}_below")
            return view
        if action == act + "th":
            return ask_input(
                c, user.id, f"{kind}_thread",
                "🗂 Отправьте ссылку на тему форума (или на любое сообщение в ней): удерживайте сообщение → "
                "«Копировать ссылку». Можно прислать номер темы. «общая» — вернуть общую тему.", act,
            )
        if action == act + "dm":
            await put(f"{kind}_media", None)
            return view
        if action == act + "db":
            await put(f"{kind}_buttons", [])
            return view
    if action == "rcs" and arg is not None and int(arg) in RM_INTERVALS:
        await put("rm_every", int(arg))
        return rc_menu
    if action == "rcx":
        await flip("rm_del")
        return rc_menu
    if action == "wcd" and arg is not None and int(arg) in dict(WELCOME_DEL):
        await put("welcome_del", int(arg))
        return welcome_menu
    if action == "cp":
        return captcha_menu
    if action == "cpt":
        await flip("captcha")
        return captcha_menu
    if action == "cpm" and arg is not None and int(arg) in CAPTCHA_MINUTES:
        await put("captcha_min", int(arg))
        return captcha_menu
    if action == "md":
        return media_menu
    if action == "mdt" and arg is not None and int(arg) < len(MEDIA_KINDS):
        k = MEDIA_KINDS[int(arg)][0]
        cur = list(setting(c, "media_block"))
        await put("media_block", [x for x in cur if x != k] if k in cur else cur + [k])
        return media_menu
    if action == "ab":
        return alpha_menu
    if action == "abt" and arg is not None and int(arg) < len(ALPHA_KEYS):
        k = ALPHA_KEYS[int(arg)]
        cur = list(setting(c, "alpha_block"))
        await put("alpha_block", [x for x in cur if x != k] if k in cur else cur + [k])
        return alpha_menu
    if action == "ml":
        return maxlen_menu
    if action == "mls" and arg is not None and int(arg) in MAXLEN_PRESETS:
        await put("maxlen", int(arg))
        return maxlen_menu
    if action == "rp":
        return repeat_menu
    if action == "rps" and arg is not None and int(arg) in REPEAT_PRESETS:
        await put("repeat", int(arg))
        return repeat_menu
    if action == "lg":
        return log_menu
    if action == "lge":
        return ask_input(c, user.id, "logchat", "✏️ Пришлите ID чата или канала (например -1001234567890) либо @username.", "lg")
    if action == "lgc":
        await put("log_chat", None)
        return log_menu
    if action in SIMPLE_TOGGLES:
        return lambda cid, a=action: simple_menu(cid, a)
    if action.startswith("t_") and action[2:] in SIMPLE_TOGGLES:
        await flip(SIMPLE_TOGGLES[action[2:]][0])
        return lambda cid, a=action[2:]: simple_menu(cid, a)
    return None


# какую страницу показать после ответа админа в личке
VIEW_AFTER_INPUT = {
    "addword": words_menu, "nighttime": night_menu, "tz": night_menu,
    "welcome_text": welcome_menu, "bye_text": bye_menu, "rules_text": rules_menu, "logchat": log_menu,
    "rm_text": rc_menu, "welcome_buttons": welcome_menu, "bye_buttons": bye_menu, "rm_buttons": rc_menu,
    "welcome_media": welcome_menu, "bye_media": bye_menu, "rm_media": rc_menu,
    "welcome_thread": welcome_menu, "bye_thread": bye_menu, "rm_thread": rc_menu,
}


async def can_manage(bot, chat_id: int, user) -> bool:
    """Настройки чата: админы бота и админы этого чата."""
    if chat_id not in allowed_chats:
        return False
    if user.id in ADMIN_IDS:
        return True
    try:
        member = await bot.get_chat_member(chat_id, user.id)
        return member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)
    except Exception:
        return False


async def chats_menu(bot, user):
    chats = [cid for cid in list(allowed_chats) if await can_manage(bot, cid, user)]
    if not chats:
        return "У вас нет прав админа ни в одном из чатов, где работает бот.", None
    rows = [[btn(f"💬 {allowed_chats[cid][:40]}", f"cfg:{cid}:menu")] for cid in chats[:50]]
    return "⚙️ <b>Настройки</b>\nВыберите чат:", InlineKeyboardMarkup(rows)


async def show_menu(q, text, markup):
    try:
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def cmd_settings(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat, msg, user = update.effective_chat, update.effective_message, update.effective_user
    if chat.type == ChatType.PRIVATE:
        text, markup = await chats_menu(context.bot, user)
        await msg.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
        return
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP) or chat.id not in allowed_chats:
        return
    if not await is_admin(update, context):
        return
    link = f"https://t.me/{context.bot.username}?start=cfg_{chat.id}"
    await msg.reply_text(
        "Настройки этого чата открываются в личке с ботом.",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("⚙️ Открыть настройки", url=link)]]),
    )


async def on_cfg(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    m = re.fullmatch(r"cfg:(-?\d+):(\w+)(?::(\d+))?", q.data or "")
    if not m:
        await q.answer()
        return
    chat_id, action, arg = int(m.group(1)), m.group(2), m.group(3)
    user, bot = q.from_user, context.bot

    if action == "chats":
        text, markup = await chats_menu(bot, user)
        await q.answer()
        await show_menu(q, text, markup)
        return
    if not await can_manage(bot, chat_id, user):
        await q.answer("Нет доступа к настройкам этого чата.", show_alert=True)
        return
    if action == "close":
        await q.answer()
        try:
            await q.message.delete()
        except Exception:
            await show_menu(q, "Настройки закрыты. Открыть снова: /settings", None)
        return

    if action == "bkd":  # скачать копию настроек этого чата (файл придёт в личку)
        try:
            await send_json(
                bot, user.id, snapshot_chat(chat_id), backup_filename("chat"),
                f"💾 Копия настроек чата «{allowed_chats.get(chat_id, chat_id)}»",
            )
            await q.answer("Файл отправлен ниже ⬇️")
        except Exception as e:
            log.warning("не удалось отправить копию настроек: %s", e)
            await q.answer("Не удалось отправить файл.", show_alert=True)
        return

    pm = re.fullmatch(r"(wc|bw|rc)(pt|pm|pb|pf)", action)
    if pm:  # просмотр шаблона: присылаем в личку
        ok, info = await preview_template(bot, chat_id, TPL_BY_ACT[pm.group(1)], pm.group(2), user)
        await q.answer(info, show_alert=not ok)
        return
    if action == "rcn":  # опубликовать повторяющееся сообщение сейчас
        try:
            ok = await rm_send(bot, chat_id)
            await q.answer("Опубликовано." if ok else "Нечего публиковать: добавьте текст или медиа.", show_alert=not ok)
        except Exception as e:
            log.warning("не удалось опубликовать: %s", e)
            await q.answer("Не получилось опубликовать: проверьте права бота в чате.", show_alert=True)
        return

    note = None
    view = main_menu
    if action == "nk":
        await storage_set_setting(chat_id, "nickwatch", not setting(chat_id, "nickwatch"))
    elif action == "lk":
        view = links_menu
    elif action == "al":
        await storage_set_setting(chat_id, "antilink", not setting(chat_id, "antilink"))
        view = links_menu
    elif action == "nm":
        view = night_menu
    elif action == "nt":
        await storage_set_setting(chat_id, "night", not setting(chat_id, "night"))
        try:
            await night_check(bot, chat_id)
        except Exception as e:
            note = f"Не удалось закрыть/открыть чат: нужны права админа «Блокировать пользователей». ({e})"
        view = night_menu
    elif action == "ntm":
        view = night_time_menu
    elif action == "nts" and arg is not None and int(arg) < len(NIGHT_PRESETS):
        start, end = NIGHT_PRESETS[int(arg)]
        chat_settings.setdefault(chat_id, {}).update(night_start=start, night_end=end)
        await storage_save_cfg(chat_id)
        try:
            await night_check(bot, chat_id)
        except Exception as e:
            note = f"Не удалось закрыть/открыть чат: {e}"
        view = night_time_menu
    elif action == "ntc":
        dm_input[user.id] = {"chat_id": chat_id, "action": "nighttime", "ts": time.monotonic()}
        await q.answer()
        await show_menu(
            q, "✏️ Отправьте время ночного режима сообщением, например: <code>23:30-07:00</code>\n"
            "(или «отмена»)", InlineKeyboardMarkup([[btn("◀️ Назад", f"cfg:{chat_id}:ntm")]]),
        )
        return
    elif action == "tzm":
        view = tz_menu
    elif action == "tz" and arg is not None and int(arg) < len(TZ_PRESETS):
        await storage_set_setting(chat_id, "tz", TZ_PRESETS[int(arg)][1])
        try:
            await night_check(bot, chat_id)
        except Exception as e:
            note = f"Не удалось закрыть/открыть чат: {e}"
        view = tz_menu
    elif action == "tzc":
        dm_input[user.id] = {"chat_id": chat_id, "action": "tz", "ts": time.monotonic()}
        await q.answer()
        await show_menu(
            q, "✏️ Отправьте часовой пояс сообщением: например <code>Asia/Tashkent</code> или <code>UTC+5</code>\n"
            "(или «отмена»)", InlineKeyboardMarkup([[btn("◀️ Назад", f"cfg:{chat_id}:tzm")]]),
        )
        return
    elif action == "wm":
        view = warn_menu
    elif action == "wl" and arg in ("2", "3", "5"):
        await storage_set_setting(chat_id, "warn_limit", int(arg))
        view = warn_menu
    elif action == "wh" and arg in ("1", "6", "24", "72"):
        await storage_set_setting(chat_id, "warn_mute_h", int(arg))
        view = warn_menu
    elif action == "wd":
        view = words_menu
    elif action == "dw" and arg is not None:
        words = stopwords.get(chat_id, [])
        if int(arg) < len(words):
            await storage_del_word(chat_id, words[int(arg)])
        view = words_menu
    elif action == "aw":
        dm_input[user.id] = {"chat_id": chat_id, "action": "addword", "ts": time.monotonic()}
        await q.answer()
        await show_menu(
            q, "✏️ Отправьте стоп-слово или фразу сообщением (или «отмена»).",
            InlineKeyboardMarkup([[btn("◀️ Назад", f"cfg:{chat_id}:wd")]]),
        )
        return
    elif action == "fr":
        view = free_menu
    elif action == "uf" and arg is not None:
        labels = free_labels(chat_id)
        if int(arg) < len(labels):
            keys = [k for k, lb in link_allow.get(chat_id, {}).items() if lb == labels[int(arg)]]
            await storage_deny_link(chat_id, keys)
        view = free_menu
    elif action == "um":
        view = users_menu
    elif action == "uw" and arg is not None:
        items = warned_users(chat_id)
        if int(arg) < len(items):
            await storage_set_warns(chat_id, items[int(arg)][0], 0)
        view = users_menu
    elif action == "more":
        view = more_menu
    elif action == "cm":
        view = commands_menu
    elif action == "tgs":
        view = tags_menu
    elif action != "menu":
        res = await cfg_extra(chat_id, action, arg, user)
        if res is None:
            await q.answer()
            return
        if isinstance(res, tuple):  # вопрос админу: ответ придёт сообщением в личке
            prompt, back = res
            await q.answer()
            await show_menu(q, prompt, InlineKeyboardMarkup([[btn("◀️ Назад", f"cfg:{chat_id}:{back}")]]))
            return
        view = res

    text, markup = view(chat_id)
    if note:
        text += f"\n\n⚠️ {html.escape(note)}"
    await q.answer()
    await show_menu(q, text, markup)


async def on_private_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Ответ админа на вопрос меню настроек (своё время, пояс, стоп-слово). Иначе бот молчит."""
    msg, user = update.effective_message, update.effective_user
    st = dm_input.get(user.id)
    if not st:
        return
    if time.monotonic() - st["ts"] > 600:
        dm_input.pop(user.id, None)
        return
    chat_id, action = st["chat_id"], st["action"]
    text = (msg.text or "").strip()
    if text.lower() in ("отмена", "cancel"):
        dm_input.pop(user.id, None)
        await msg.reply_text("Отменено.")
        return
    if not await can_manage(context.bot, chat_id, user):
        dm_input.pop(user.id, None)
        return
    note = None
    if action.endswith("_media"):
        await msg.reply_text("Пришлите фото, гифку, видео или файл (или напишите «отмена»).")
        return
    if action == "addword":
        word = text.lower()
        if not 2 <= len(word) <= 50:
            await msg.reply_text("Нужно от 2 до 50 символов. Попробуйте ещё раз или напишите «отмена».")
            return
        await storage_add_word(chat_id, word)
    elif action == "nighttime":
        m = NIGHT_TIME_RX.fullmatch(text)
        if not m or int(m.group(1)) > 23 or int(m.group(3)) > 23 or int(m.group(2)) > 59 or int(m.group(4)) > 59:
            await msg.reply_text("Не понял. Формат: 23:30-07:00. Попробуйте ещё раз или напишите «отмена».")
            return
        start = f"{int(m.group(1)):02d}:{m.group(2)}"
        end = f"{int(m.group(3)):02d}:{m.group(4)}"
        chat_settings.setdefault(chat_id, {}).update(night_start=start, night_end=end)
        await storage_save_cfg(chat_id)
    elif action == "tz":
        if get_tz(text) is None:
            await msg.reply_text("Не знаю такой пояс. Примеры: Europe/Moscow, Asia/Tashkent, UTC+5. Или «отмена».")
            return
        await storage_set_setting(chat_id, "tz", norm_tz(text))
    elif action in ("welcome_thread", "bye_thread", "rm_thread"):
        th, err = parse_topic(text)
        if err:
            await msg.reply_text(err + "\nПопробуйте ещё раз или напишите «отмена».")
            return
        await storage_set_setting(chat_id, action, th)
    elif action in ("welcome_buttons", "bye_buttons", "rm_buttons"):
        rows, err = parse_buttons(text)
        if err:
            await msg.reply_text(err + "\nПопробуйте ещё раз или напишите «отмена».")
            return
        await storage_set_setting(chat_id, action, rows)
    elif action in ("welcome_text", "bye_text", "rules_text", "rm_text"):
        if not 1 <= len(text) <= 1500:
            await msg.reply_text("Нужно от 1 до 1500 символов. Попробуйте ещё раз или напишите «отмена».")
            return
        await storage_set_setting(chat_id, action, text)
    elif action == "logchat":
        target = int(text) if re.fullmatch(r"-?\d+", text) else text
        try:
            target_chat = await context.bot.get_chat(target)
            await context.bot.send_message(
                target_chat.id, f"✅ Журнал событий чата «{allowed_chats.get(chat_id, chat_id)}» подключён сюда."
            )
        except Exception as e:
            await msg.reply_text(
                f"Не получилось: {e}\nДобавьте бота админом в этот чат или канал и пришлите ID снова (или «отмена»)."
            )
            return
        await storage_set_setting(chat_id, "log_chat", target_chat.id)
    dm_input.pop(user.id, None)
    if action in ("nighttime", "tz"):
        try:
            await night_check(context.bot, chat_id)
        except Exception as e:
            note = f"Не удалось закрыть/открыть чат: {e}"
    view = VIEW_AFTER_INPUT.get(action, night_menu)
    mtext, markup = view(chat_id)
    if note:
        mtext += f"\n\n⚠️ {html.escape(note)}"
    await msg.reply_text("✅ Готово.\n\n" + mtext, parse_mode=ParseMode.HTML, reply_markup=markup)


# ---------------------------------------------------------------- журнал, новички, капча, фильтры, @admin, заявки

MEDIA_KINDS = [
    ("sticker", "Стикеры"), ("animation", "GIF"), ("photo", "Фото"), ("video", "Видео"),
    ("voice", "Голосовые"), ("video_note", "Кружки"), ("document", "Файлы"), ("audio", "Аудио"),
    ("poll", "Опросы"), ("forward", "Пересылки"),
]
MEDIA_NAMES = dict(MEDIA_KINDS)
ALPHABETS = {
    "arabic": ("Арабский", r"[\u0600-\u06FF\u0750-\u077F\u08A0-\u08FF\uFB50-\uFDFF\uFE70-\uFEFF]"),
    "cjk": ("Китайский/японский", r"[\u3040-\u30FF\u3400-\u4DBF\u4E00-\u9FFF]"),
    "hangul": ("Корейский", r"[\u1100-\u11FF\uAC00-\uD7AF]"),
    "hebrew": ("Иврит", r"[\u0590-\u05FF]"),
    "thai": ("Тайский", r"[\u0E00-\u0E7F]"),
    "devanagari": ("Деванагари", r"[\u0900-\u097F]"),
}
ALPHA_KEYS = list(ALPHABETS)
ALPHA_RX = {k: re.compile(v[1]) for k, v in ALPHABETS.items()}
ADMIN_CALL_RX = re.compile(r"(?<!\w)@admins?(?!\w)", re.IGNORECASE)
REPEAT_WINDOW = 120  # секунд: за это время одинаковые сообщения считаются повторами


def mention(user_id: int, name: str) -> str:
    return f'<a href="tg://user?id={user_id}">{html.escape(name)}</a>'


def snippet(msg) -> str:
    t = (msg.text or msg.caption or "").strip()
    return f"\n<code>{html.escape(t[:100])}</code>" if t else ""


async def log_event(bot, chat_id: int, text: str):
    """Запись в канал событий (если он подключён в настройках)."""
    target = setting(chat_id, "log_chat")
    if not target:
        return
    try:
        await bot.send_message(
            target, f"📋 <b>{cfg_title(chat_id)}</b>\n{text}", parse_mode=ParseMode.HTML
        )
    except Exception as e:
        log.warning("не удалось записать в журнал событий: %s", e)


async def soft_violation(bot, msg, chat_id: int, user, label: str, reason: str, thread=None):
    """Нарушение без предупреждения: сообщение удаляется, в чат короткое уведомление."""
    try:
        await msg.delete()
    except Exception as e:
        log.warning("не удалось удалить сообщение (нужно право «Удалять сообщения»): %s", e)
        raise ApplicationHandlerStop
    await notice(bot, chat_id, f"🚫 {label}: {reason}.", thread)
    await log_event(bot, chat_id, f"🚫 Удалено ({reason}) у {label}{snippet(msg)}")
    raise ApplicationHandlerStop


def media_kinds(msg) -> set:
    kinds = set()
    if msg.sticker:
        kinds.add("sticker")
    if msg.animation:
        kinds.add("animation")
    elif msg.document:  # гифка приходит и как animation, и как document
        kinds.add("document")
    if msg.photo:
        kinds.add("photo")
    if msg.video:
        kinds.add("video")
    if msg.voice:
        kinds.add("voice")
    if msg.video_note:
        kinds.add("video_note")
    if msg.audio:
        kinds.add("audio")
    if msg.poll:
        kinds.add("poll")
    forwarded = getattr(msg, "forward_origin", None) or getattr(msg, "forward_date", None)
    if forwarded and not msg.is_automatic_forward:
        kinds.add("forward")
    return kinds


# ---------- приветствие, прощание, правила

def fill_template(text: str, user, chat_id: int) -> str:
    """Подставляет {имя} {ник} {чат} {id}; остальной текст экранируется."""
    s = html.escape(text)
    nick = ("@" + user.username) if user.username else html.escape(user.full_name)
    return (
        s.replace("{имя}", mention(user.id, user.full_name))
        .replace("{ник}", nick)
        .replace("{чат}", cfg_title(chat_id))
        .replace("{id}", str(user.id))
    )


async def send_welcome(bot, chat_id: int, user, thread=None):
    if not setting(chat_id, "welcome_on"):
        return
    try:
        m = await send_template(bot, chat_id, "welcome", user, thread=thread)
        delay = setting(chat_id, "welcome_del")
        if m and delay:
            spawn(delete_later(bot, chat_id, m.message_id, delay))
    except Exception as e:
        log.warning("не удалось отправить приветствие: %s", e)


async def cmd_rules(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/rules — правила чата (для всех участников)."""
    chat, msg = update.effective_chat, update.effective_message
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP) or chat.id not in allowed_chats:
        return
    text = setting(chat.id, "rules_text")
    if not text:
        return
    await msg.reply_text("📜 <b>Правила чата</b>\n\n" + html.escape(text), parse_mode=ParseMode.HTML)


# ---------- капча

async def kick_user(bot, chat_id: int, uid: int):
    await bot.ban_chat_member(chat_id, uid)
    await bot.unban_chat_member(chat_id, uid)  # выгнан, но может вернуться


async def captcha_timeout(bot, chat_id: int, uid: int, delay: float):
    await asyncio.sleep(delay)
    p = captcha_pending.pop((chat_id, uid), None)
    if not p:
        return
    silent_left.add((chat_id, uid))
    try:
        await kick_user(bot, chat_id, uid)
    except Exception as e:
        log.warning("не удалось исключить не прошедшего капчу: %s", e)
    try:
        await bot.delete_message(chat_id, p["msg_id"])
    except Exception:
        pass
    await log_event(bot, chat_id, f"🧠 Капча не пройдена: {mention(uid, p['name'])} исключён.")


async def start_captcha(bot, chat_id: int, user, thread=None) -> bool:
    minutes = setting(chat_id, "captcha_min")
    secs = minutes * 60
    try:  # мут с запасом: если бот перезапустится, ограничение само снимется
        await do_mute(bot, chat_id, user.id, secs + 60)
    except Exception as e:
        log.warning("капча: не удалось ограничить новичка (нужны права админа): %s", e)
        return False
    kb = InlineKeyboardMarkup([[btn("✅ Я не бот", f"cap:{chat_id}:{user.id}")]])
    try:
        m = await bot.send_message(
            chat_id,
            f"👋 {mention(user.id, user.full_name)}, нажмите кнопку в течение {minutes} мин., "
            "иначе вы будете исключены из чата.",
            parse_mode=ParseMode.HTML, reply_markup=kb, message_thread_id=thread,
        )
    except Exception as e:
        log.warning("капча: не удалось отправить сообщение: %s", e)
        return False
    task = asyncio.create_task(captcha_timeout(bot, chat_id, user.id, secs))
    captcha_pending[(chat_id, user.id)] = {
        "msg_id": m.message_id, "task": task, "thread": thread, "name": user.full_name,
    }
    return True


async def on_captcha(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    m = re.fullmatch(r"cap:(-?\d+):(\d+)", q.data or "")
    if not m:
        await q.answer()
        return
    chat_id, uid = int(m.group(1)), int(m.group(2))
    if q.from_user.id != uid:
        await q.answer("Эта кнопка не для вас.", show_alert=True)
        return
    p = captcha_pending.pop((chat_id, uid), None)
    if not p:
        await q.answer("Время вышло или проверка уже пройдена.")
        return
    p["task"].cancel()
    try:
        await do_unmute(context.bot, chat_id, uid)
    except Exception as e:
        log.warning("капча: не удалось снять ограничение: %s", e)
    await q.answer("Добро пожаловать!")
    try:
        await q.message.delete()
    except Exception:
        pass
    await send_welcome(context.bot, chat_id, q.from_user, p.get("thread"))


# ---------- вход и выход участников

async def on_members(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg, chat = update.effective_message, update.effective_chat
    if not msg or chat.id not in allowed_chats:
        return
    bot = context.bot
    thread = msg.message_thread_id if msg.is_topic_message else None
    for m in msg.new_chat_members or ():
        if m.id == bot.id:
            continue
        if m.is_bot:  # бот-страж: ботов добавляют только админы
            adder = msg.from_user
            if setting(chat.id, "bot_guard") and adder and adder.id != m.id and not await is_exempt(bot, chat.id, adder):
                try:
                    await kick_user(bot, chat.id, m.id)
                    await notice(bot, chat.id, f"🕵️ Бот {mention(m.id, m.full_name)} добавлен не админом и исключён.", thread)
                    await log_event(bot, chat.id, f"🕵️ Исключён бот {mention(m.id, m.full_name)}, добавил {user_key_label(adder)[1]}")
                except Exception as e:
                    log.warning("бот-страж: не удалось исключить бота: %s", e)
            continue
        await track_user(m)
        if setting(chat.id, "captcha") and not await is_exempt(bot, chat.id, m):
            if await start_captcha(bot, chat.id, m, thread):
                continue
        await send_welcome(bot, chat.id, m, thread)
    left = msg.left_chat_member
    if left and left.id != bot.id and not left.is_bot:
        p = captcha_pending.pop((chat.id, left.id), None)
        if p:  # ушёл, не пройдя капчу
            p["task"].cancel()
            try:
                await bot.delete_message(chat.id, p["msg_id"])
            except Exception:
                pass
        elif (chat.id, left.id) in silent_left:
            silent_left.discard((chat.id, left.id))
        elif setting(chat.id, "bye_on"):
            try:
                await send_template(bot, chat.id, "bye", left, thread=thread)
            except Exception as e:
                log.warning("не удалось отправить прощание: %s", e)
    if setting(chat.id, "del_service"):
        try:
            await msg.delete()
        except Exception:
            pass


# ---------- @admin и /report

def msg_link(chat, message_id: int):
    if chat.username:
        return f"https://t.me/{chat.username}/{message_id}"
    cid = str(chat.id)
    if cid.startswith("-100"):
        return f"https://t.me/c/{cid[4:]}/{message_id}"
    return None


async def call_admins(bot, chat, msg, user, reason: str = ""):
    now = time.monotonic()
    if now - call_last.get(chat.id, -1e9) < 60:  # не чаще раза в минуту
        return
    call_last[chat.id] = now
    try:
        admins = await bot.get_chat_administrators(chat.id)
    except Exception as e:
        log.warning("не удалось получить список админов: %s", e)
        return
    mentions = "".join(
        f'<a href="tg://user?id={a.user.id}">\u200b</a>' for a in admins if not a.user.is_bot
    )
    target = msg.reply_to_message or msg
    link = msg_link(chat, target.message_id)
    label = user_key_label(user)[1]
    text = f"🚨 {label} зовёт админов"
    if reason:
        text += f": {html.escape(reason)}"
    if link:
        text += f'\n<a href="{link}">Перейти к сообщению</a>'
    try:
        await target.reply_text(text + mentions, parse_mode=ParseMode.HTML)
    except Exception as e:
        log.warning("не удалось позвать админов: %s", e)
        return
    await log_event(bot, chat.id, f"🚨 {label} позвал админов" + (f": {html.escape(reason)}" if reason else "") + (f'\n<a href="{link}">Сообщение</a>' if link else ""))


async def cmd_report(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/report [причина] — позвать админов (ответом на сообщение нарушителя)."""
    chat, msg, user = update.effective_chat, update.effective_message, update.effective_user
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP) or chat.id not in allowed_chats:
        return
    if not user or not setting(chat.id, "call_admin"):
        return
    await call_admins(context.bot, chat, msg, user, " ".join(context.args or []))


# ---------- заявки на вступление (режим одобрения)

async def on_join_request(update: Update, context: ContextTypes.DEFAULT_TYPE):
    r = update.chat_join_request
    chat, user, bot = r.chat, r.from_user, context.bot
    if chat.id not in allowed_chats or not setting(chat.id, "join_mode"):
        return
    key, label = user_key_label(user)
    if black_entry(key, user.id):
        try:
            await bot.decline_chat_join_request(chat.id, user.id)
        except Exception as e:
            log.warning("не удалось отклонить заявку: %s", e)
        await log_event(bot, chat.id, f"📨 Заявка {label} отклонена автоматически: чёрный список.")
        return
    kb = InlineKeyboardMarkup([[
        btn("✅ Принять", f"jr:ok:{chat.id}:{user.id}"),
        btn("❌ Отклонить", f"jr:no:{chat.id}:{user.id}"),
    ]])
    text = f"📨 <b>Заявка на вступление</b>\n{cfg_title(chat.id)}\n{label} · ID <code>{user.id}</code>"
    if getattr(r, "bio", None):
        text += f"\nО себе: {html.escape(r.bio[:200])}"
    for target in (setting(chat.id, "log_chat"), chat.id):
        if not target:
            continue
        try:
            await bot.send_message(target, text, parse_mode=ParseMode.HTML, reply_markup=kb)
            return
        except Exception as e:
            log.warning("не удалось отправить заявку в %s: %s", target, e)


async def on_join_decision(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    m = re.fullmatch(r"jr:(ok|no):(-?\d+):(\d+)", q.data or "")
    if not m:
        await q.answer()
        return
    ok, chat_id, uid = m.group(1) == "ok", int(m.group(2)), int(m.group(3))
    if not await can_manage(context.bot, chat_id, q.from_user):
        await q.answer("Решать могут только админы чата.", show_alert=True)
        return
    try:
        if ok:
            await context.bot.approve_chat_join_request(chat_id, uid)
        else:
            await context.bot.decline_chat_join_request(chat_id, uid)
    except Exception as e:
        await q.answer(f"Не вышло: {e}", show_alert=True)
        return
    who = re.sub("<[^>]+>", "", user_key_label(q.from_user)[1])
    await q.answer()
    await q.edit_message_text(f"{'✅ Принято' if ok else '❌ Отклонено'} ({who})\n\n{q.message.text or ''}")


# ---------------------------------------------------------------- резервные копии

BACKUP_FORMAT = "games-bot-backup"
BACKUP_VERSION = 1
AUTO_BACKUP = os.environ.get("AUTO_BACKUP", "1") != "0"  # ежедневная автокопия админам бота
BACKUP_CHAT_ID = os.environ.get("BACKUP_CHAT_ID", "").strip()  # куда слать копии вместо личек (необязательно)
_bt = re.fullmatch(r"(\d{1,2}):(\d{2})", os.environ.get("BACKUP_TIME", "04:00").strip())
BACKUP_HM = (int(_bt.group(1)), int(_bt.group(2))) if _bt and int(_bt.group(1)) < 24 and int(_bt.group(2)) < 60 else (4, 0)
CHAT_SKIP_KEYS = ("night_locked", "night_perms", "rm_last", "rm_last_msg")  # состояние ночного режима в копию не входит
restore_pending: dict[int, dict] = {}
restore_seq = 0


def now_iso() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def snapshot_full() -> dict:
    """Все данные бота одним словарём (игры и временные данные в копию не входят)."""
    top_uid = {k: u for u, k in perm_top_uids.items()}
    return {
        "format": BACKUP_FORMAT, "version": BACKUP_VERSION, "scope": "full", "created": now_iso(),
        "chats": {str(k): v for k, v in allowed_chats.items()},
        "tops": [{"key": k, "label": v, "uid": top_uid.get(k)} for k, v in perm_tops.items()],
        "debts": [{"id": i, **d} for i, d in debts.items()],
        "blacklist": [{"key": k, **e} for k, e in blacklist.items()],
        "triggers": [{"id": i, **t} for i, t in triggers.items()],
        "chat_settings": {str(c): dict(s) for c, s in chat_settings.items()},
        "stopwords": {str(c): list(w) for c, w in stopwords.items()},
        "link_allow": {str(c): dict(m) for c, m in link_allow.items()},
        "warns": [[c, u, n] for (c, u), n in warns.items()],
        "names": {str(u): r for u, r in known_names.items()},
        "seen_users": dict(seen_users),
    }


def snapshot_chat(chat_id: int) -> dict:
    """Настройки одного чата: можно восстановить в нём же или перенести в другой чат."""
    st = {k: v for k, v in chat_settings.get(chat_id, {}).items() if k not in CHAT_SKIP_KEYS}
    return {
        "format": BACKUP_FORMAT, "version": BACKUP_VERSION, "scope": "chat", "created": now_iso(),
        "chat_id": chat_id, "title": allowed_chats.get(chat_id, ""),
        "settings": st,
        "stopwords": list(stopwords.get(chat_id, [])),
        "link_allow": dict(link_allow.get(chat_id, {})),
        "triggers": [
            {k: t[k] for k in ("phrase", "kind", "file_id", "text", "src_chat", "src_msg")}
            for t in triggers.values() if t.get("chat_id") == chat_id
        ],
    }


def parse_backup(raw: bytes):
    """-> (данные, None) или (None, текст ошибки)."""
    try:
        d = json.loads(raw.decode("utf-8"))
    except Exception:
        return None, "Это не файл резервной копии (не читается как JSON)."
    if not isinstance(d, dict) or d.get("format") != BACKUP_FORMAT:
        return None, "Это не файл резервной копии этого бота."
    if d.get("version") != BACKUP_VERSION:
        return None, f"Версия копии ({d.get('version')}) не поддерживается."
    if d.get("scope") not in ("full", "chat"):
        return None, "Неизвестный тип копии."
    return d, None


def full_summary(d: dict) -> str:
    n_words = sum(len(w) for w in d.get("stopwords", {}).values())
    n_free = sum(len(set(m.values())) for m in d.get("link_allow", {}).values())
    return (
        f"📦 <b>Полная копия</b> от {html.escape(str(d.get('created', '?')))}\n"
        f"Чатов: {len(d.get('chats', {}))} · настроек чатов: {len(d.get('chat_settings', {}))}\n"
        f"Постоянных топов: {len(d.get('tops', []))} · долгов: {len(d.get('debts', []))} · "
        f"в чёрном списке: {len(d.get('blacklist', []))}\n"
        f"Триггеров: {len(d.get('triggers', []))} · стоп-слов: {n_words} · разрешений на ссылки: {n_free}\n"
        f"Предупреждений: {len(d.get('warns', []))}"
    )


def chat_summary_of(d: dict, target: int) -> str:
    n_free = len(set(d.get("link_allow", {}).values()))
    return (
        f"📦 <b>Копия настроек чата</b> «{html.escape(str(d.get('title', '')))}» от "
        f"{html.escape(str(d.get('created', '?')))}\n"
        f"Будет применена к чату: {html.escape(allowed_chats.get(target, str(target)))}\n"
        f"Настроек: {len(d.get('settings', {}))} · стоп-слов: {len(d.get('stopwords', []))} · "
        f"разрешений на ссылки: {n_free} · триггеров: {len(d.get('triggers', []))}"
    )


def apply_full(d: dict):
    """Заменяет все данные в памяти данными из копии. Сначала всё разбирается, и только потом подменяется."""
    new_chats = {int(k): str(v) for k, v in d.get("chats", {}).items()}
    new_tops, new_top_uids = {}, {}
    for t in d.get("tops", []):
        new_tops[str(t["key"])] = str(t.get("label", ""))
        if t.get("uid"):
            new_top_uids[int(t["uid"])] = str(t["key"])
    new_debts = {
        int(x["id"]): {"key": x["key"], "label": x.get("label", ""), "title": x["title"], "uid": x.get("uid")}
        for x in d.get("debts", [])
    }
    new_black = {
        x["key"]: {"label": x.get("label", ""), "reason": x.get("reason", ""), "uid": x.get("uid")}
        for x in d.get("blacklist", [])
    }
    new_trig = {
        int(x["id"]): make_trigger(
            x["phrase"], x["kind"], x.get("file_id"), x.get("text"), x.get("src_chat"), x.get("src_msg"), x.get("chat_id")
        )
        for x in d.get("triggers", [])
    }
    legacy = [t for t in new_trig.values() if t.get("chat_id") is None]  # копия старого формата: триггеры были общими
    if legacy:
        for i in [i for i, t in new_trig.items() if t.get("chat_id") is None]:
            del new_trig[i]
        nxt = max(new_trig, default=0) + 1
        for cid in new_chats:
            for t in legacy:
                new_trig[nxt] = make_trigger(
                    t["phrase"], t["kind"], t["file_id"], t["text"], t.get("src_chat"), t.get("src_msg"), cid
                )
                nxt += 1
    new_cfg = {int(k): dict(v) for k, v in d.get("chat_settings", {}).items()}
    new_words = {int(k): [str(w) for w in v] for k, v in d.get("stopwords", {}).items()}
    new_free = {int(k): {str(a): str(b) for a, b in v.items()} for k, v in d.get("link_allow", {}).items()}
    new_warns = {(int(c), int(u)): int(n) for c, u, n in d.get("warns", [])}
    new_names = {
        int(k): {"username": v.get("username"), "name": v.get("name", ""), "hist": list(v.get("hist", []))}
        for k, v in d.get("names", {}).items()
    }
    new_seen = {str(k): int(v) for k, v in d.get("seen_users", {}).items()}
    # состояние ночного режима берём живое: если чат сейчас закрыт ночью, бот должен суметь его открыть
    for c, st in list(chat_settings.items()):
        if st.get("night_locked"):
            new_cfg.setdefault(c, {}).update(night_locked=True, night_perms=st.get("night_perms"))
    for c, st in new_cfg.items():
        if not st.get("night_locked"):
            st.pop("night_locked", None)
            st.pop("night_perms", None)
    for target, new in (
        (allowed_chats, new_chats), (perm_tops, new_tops), (perm_top_uids, new_top_uids), (debts, new_debts),
        (blacklist, new_black), (triggers, new_trig), (chat_settings, new_cfg), (stopwords, new_words),
        (link_allow, new_free), (warns, new_warns), (known_names, new_names), (seen_users, new_seen),
    ):
        target.clear()
        target.update(new)


def apply_chat(d: dict, chat_id: int):
    st = {k: v for k, v in dict(d.get("settings", {})).items() if k not in CHAT_SKIP_KEYS}
    live = chat_settings.get(chat_id, {})
    st.update({k: live[k] for k in CHAT_SKIP_KEYS if k in live})
    words = [str(w) for w in d.get("stopwords", [])]
    free = {str(a): str(b) for a, b in dict(d.get("link_allow", {})).items()}
    chat_settings[chat_id] = st
    stopwords[chat_id] = words
    link_allow[chat_id] = free
    if "triggers" in d:  # в копиях старого формата триггеров нет — тогда триггеры чата не трогаем
        for i in [i for i, t in triggers.items() if t.get("chat_id") == chat_id]:
            del triggers[i]
        nxt = max(triggers, default=0) + 1
        for x in d["triggers"]:
            triggers[nxt] = make_trigger(
                x["phrase"], x["kind"], x.get("file_id"), x.get("text"), x.get("src_chat"), x.get("src_msg"), chat_id
            )
            nxt += 1


async def storage_replace_all() -> bool:
    """После полного восстановления: перезаписывает все таблицы данными из памяти (одной транзакцией)."""
    if pool is None:
        save_file()
        return True
    try:
        async with pool.acquire() as c:
            async with c.transaction():
                for t in ("chats", "tops", "debts", "blacklist", "triggers", "link_allow", "stopwords",
                          "chat_cfg", "warns", "seen_users", "user_names"):
                    await c.execute(f"DELETE FROM {t}")
                await c.executemany("INSERT INTO chats (chat_id, title) VALUES ($1, $2)", list(allowed_chats.items()))
                top_uid = {k: u for u, k in perm_top_uids.items()}
                await c.executemany(
                    "INSERT INTO tops (user_key, label, user_id) VALUES ($1, $2, $3)",
                    [(k, v, top_uid.get(k)) for k, v in perm_tops.items()],
                )
                await c.executemany(
                    "INSERT INTO debts (id, user_key, label, title, user_id) VALUES ($1, $2, $3, $4, $5)",
                    [(i, d["key"], d["label"], d["title"], d.get("uid")) for i, d in debts.items()],
                )
                await c.executemany(
                    "INSERT INTO blacklist (user_key, label, reason, user_id) VALUES ($1, $2, $3, $4)",
                    [(k, e["label"], e.get("reason", ""), e.get("uid")) for k, e in blacklist.items()],
                )
                await c.executemany(
                    "INSERT INTO triggers (id, phrase, kind, file_id, content, src_chat, src_msg, chat_id) "
                    "VALUES ($1, $2, $3, $4, $5, $6, $7, $8)",
                    [(i, t["phrase"], t["kind"], t.get("file_id"), t.get("text"), t.get("src_chat"), t.get("src_msg"),
                      t.get("chat_id")) for i, t in triggers.items()],
                )
                await c.executemany(
                    "INSERT INTO link_allow (chat_id, user_key, label) VALUES ($1, $2, $3)",
                    [(ch, k, lb) for ch, m in link_allow.items() for k, lb in m.items()],
                )
                await c.executemany(
                    "INSERT INTO stopwords (chat_id, word) VALUES ($1, $2) ON CONFLICT DO NOTHING",
                    [(ch, w) for ch, ws in stopwords.items() for w in ws],
                )
                await c.executemany(
                    "INSERT INTO chat_cfg (chat_id, data) VALUES ($1, $2)",
                    [(ch, json.dumps(st, ensure_ascii=False)) for ch, st in chat_settings.items()],
                )
                await c.executemany(
                    "INSERT INTO warns (chat_id, user_id, cnt) VALUES ($1, $2, $3)",
                    [(ch, u, n) for (ch, u), n in warns.items()],
                )
                await c.executemany(
                    "INSERT INTO seen_users (username, user_id) VALUES ($1, $2)", list(seen_users.items())
                )
                await c.executemany(
                    "INSERT INTO user_names (user_id, username, name, hist) VALUES ($1, $2, $3, $4)",
                    [(u, r["username"], r["name"], json.dumps(r["hist"], ensure_ascii=False))
                     for u, r in known_names.items()],
                )
        return True
    except Exception as e:
        log.error("не удалось записать восстановленные данные в базу: %s", e)
        return False


async def persist_chat(chat_id: int) -> bool:
    """После восстановления настроек одного чата: записывает только его строки."""
    ok = await storage_save_cfg(chat_id)
    ok = await db_exec("DELETE FROM stopwords WHERE chat_id = $1", chat_id) and ok
    for w in stopwords.get(chat_id, []):
        ok = await db_exec(
            "INSERT INTO stopwords (chat_id, word) VALUES ($1, $2) ON CONFLICT DO NOTHING", chat_id, w
        ) and ok
    ok = await db_exec("DELETE FROM link_allow WHERE chat_id = $1", chat_id) and ok
    for k, lb in link_allow.get(chat_id, {}).items():
        ok = await db_exec(
            "INSERT INTO link_allow (chat_id, user_key, label) VALUES ($1, $2, $3)", chat_id, k, lb
        ) and ok
    ok = await db_exec("DELETE FROM triggers WHERE chat_id = $1", chat_id) and ok
    for i, t in triggers.items():
        if t.get("chat_id") == chat_id:
            ok = await db_exec(
                "INSERT INTO triggers (id, phrase, kind, file_id, content, src_chat, src_msg, chat_id) "
                "VALUES ($1, $2, $3, $4, $5, $6, $7, $8)",
                i, t["phrase"], t["kind"], t.get("file_id"), t.get("text"), t.get("src_chat"), t.get("src_msg"), chat_id,
            ) and ok
    return ok


def backup_filename(prefix: str) -> str:
    return f"{prefix}_{datetime.now(timezone.utc).strftime('%Y-%m-%d_%H%M')}.json"


async def send_json(bot, target, data: dict, filename: str, caption: str):
    raw = json.dumps(data, ensure_ascii=False, indent=1).encode("utf-8")
    await bot.send_document(target, document=io.BytesIO(raw), filename=filename, caption=caption)


def backup_targets() -> list:
    if re.fullmatch(r"-?\d+", BACKUP_CHAT_ID):
        return [int(BACKUP_CHAT_ID)]
    return sorted(ADMIN_IDS)


async def send_full_backup(bot, targets: list, caption: str) -> int:
    data, n = snapshot_full(), 0
    for t in targets:
        try:
            await send_json(bot, t, data, backup_filename("backup"), caption)
            n += 1
        except Exception as e:
            log.warning("не удалось отправить копию в %s (админ должен нажать Start у бота): %s", t, e)
    return n


async def backup_loop(bot):
    """Раз в сутки (после BACKUP_TIME по часовому поясу DEFAULT_TZ) присылает полную копию админам бота."""
    tz = get_tz(DEFAULT_TZ) or timezone.utc
    now = datetime.now(tz)
    last = now.date() if (now.hour, now.minute) >= BACKUP_HM else None  # при запуске после времени копии — ждём завтра
    while True:
        await asyncio.sleep(300)
        now = datetime.now(tz)
        if now.date() != last and (now.hour, now.minute) >= BACKUP_HM:
            last = now.date()
            targets = backup_targets()
            if not targets:
                continue
            n = await send_full_backup(bot, targets, f"💾 Автоматическая копия данных бота ({now:%d.%m.%Y})")
            log.info("автокопия отправлена: %d из %d", n, len(targets))


async def cmd_backup(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/backup — в личке (админ бота): полная копия; в группе (админ чата): настройки этого чата, файл придёт в личку."""
    chat, user, msg = update.effective_chat, update.effective_user, update.effective_message
    if chat.type == ChatType.PRIVATE:
        if not is_bot_admin(user):
            await msg.reply_text(no_access_text(user))
            return
        if not await send_full_backup(context.bot, [user.id], "💾 Полная копия данных бота"):
            await msg.reply_text("⚠️ Не удалось отправить файл.")
        return
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP) or chat.id not in allowed_chats:
        return
    if not await is_admin(update, context):
        await msg.reply_text("Команда только для админов.")
        return
    try:
        await send_json(
            context.bot, user.id, snapshot_chat(chat.id), backup_filename("chat"),
            f"💾 Копия настроек чата «{allowed_chats[chat.id]}»",
        )
    except Exception as e:
        log.warning("не удалось отправить копию настроек в личку: %s", e)
        await msg.reply_text("⚠️ Не могу написать вам в личку: откройте бота, нажмите Start и повторите /backup.")
        return
    await msg.reply_text("📤 Отправил копию настроек этого чата вам в личку.")


async def cmd_restore(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/restore — ответом на файл копии. Перед применением бот показывает, что внутри, и просит подтверждение."""
    global restore_seq
    chat, user, msg = update.effective_chat, update.effective_user, update.effective_message
    private = chat.type == ChatType.PRIVATE
    if not private:
        if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP) or chat.id not in allowed_chats:
            return
        if not await is_admin(update, context):
            await msg.reply_text("Команда только для админов.")
            return
    r = msg.reply_to_message
    doc = r.document if r else None
    if not doc:
        await msg.reply_text(
            "Отправьте файл копии и ответьте на него командой /restore.\n"
            "Копию делает /backup: в личке с ботом — полную (для админов бота), в группе — настройки чата."
        )
        return
    if doc.file_size and doc.file_size > 5 * 1024 * 1024:
        await msg.reply_text("Файл слишком большой для копии.")
        return
    try:
        f = await context.bot.get_file(doc.file_id)
        raw = bytes(await f.download_as_bytearray())
    except Exception as e:
        await msg.reply_text(f"⚠️ Не удалось скачать файл: {e}")
        return
    data, err = parse_backup(raw)
    if err:
        await msg.reply_text(err)
        return
    target = None
    if data["scope"] == "full":
        if not (private and is_bot_admin(user)):
            await msg.reply_text("Полную копию восстанавливает только админ бота и только в личке с ботом.")
            return
        summary = full_summary(data)
        warning = "\n\n⚠️ Все текущие данные будут заменены. Перед этим бот пришлёт вам копию текущего состояния."
    else:
        target = int(data.get("chat_id") or 0) if private else chat.id
        if target not in allowed_chats:
            await msg.reply_text("Этого чата нет в списке бота. Сначала добавьте его: /addchat. "
                                 "Чтобы перенести настройки в другой чат, отправьте /restore в самом чате.")
            return
        if not await can_manage(context.bot, target, user):
            await msg.reply_text("Нет доступа к настройкам этого чата.")
            return
        summary = chat_summary_of(data, target)
        warning = "\n\n⚠️ Текущие настройки, стоп-слова и разрешения на ссылки этого чата будут заменены."
    now = time.monotonic()
    for k in [k for k, v in restore_pending.items() if now - v["ts"] > 600]:
        del restore_pending[k]
    restore_seq += 1
    restore_pending[restore_seq] = {"data": data, "scope": data["scope"], "target": target, "uid": user.id, "ts": now}
    kb = InlineKeyboardMarkup([[btn("✅ Восстановить", f"rs:ok:{restore_seq}"), btn("✖️ Отмена", f"rs:no:{restore_seq}")]])
    await msg.reply_text(summary + warning, parse_mode=ParseMode.HTML, reply_markup=kb)


async def on_restore_choice(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    m = re.fullmatch(r"rs:(ok|no):(\d+)", q.data or "")
    if not m:
        await q.answer()
        return
    p = restore_pending.get(int(m.group(2)))
    if not p:
        await q.answer("Время вышло. Повторите /restore.", show_alert=True)
        return
    if q.from_user.id != p["uid"]:
        await q.answer("Это не ваш запрос.", show_alert=True)
        return
    restore_pending.pop(int(m.group(2)), None)
    if m.group(1) == "no":
        await q.answer()
        await q.edit_message_text("Восстановление отменено.")
        return
    bot = context.bot
    try:
        if p["scope"] == "full":
            if not is_bot_admin(q.from_user):
                await q.answer("Только админ бота.", show_alert=True)
                return
            await send_full_backup(bot, [q.from_user.id], "💾 Копия перед восстановлением")
            apply_full(p["data"])
            ok = await storage_replace_all()
            text = "✅ Данные восстановлены из копии."
        else:
            target = p["target"]
            if not await can_manage(bot, target, q.from_user):
                await q.answer("Нет доступа к настройкам этого чата.", show_alert=True)
                return
            apply_chat(p["data"], target)
            ok = await persist_chat(target)
            text = f"✅ Настройки чата «{allowed_chats.get(target, target)}» восстановлены."
    except Exception as e:
        log.error("восстановление не удалось: %s", e)
        await q.answer()
        await q.edit_message_text(f"⚠️ Не удалось восстановить: {e}")
        return
    if not ok:
        text += "\n⚠️ В базу записать не удалось: после перезапуска бота данные вернутся к прежним."
    await q.answer()
    await q.edit_message_text(text)


def backup_menu(chat_id: int):
    c = chat_id
    text = (
        "💾 <b>Резервная копия</b>\n\n"
        "Файл с настройками этого чата: параметры, стоп-слова, разрешения на ссылки. "
        "Его можно восстановить здесь же или перенести в другой чат.\n\n"
        "Как восстановить: отправьте файл боту (или в нужный чат) и ответьте на него командой /restore.\n"
        "Полная копия всех данных бота (чаты, топы, долги, чёрный список, триггеры) — /backup в личке, "
        "для админов бота. Её же бот присылает раз в сутки."
    )
    rows = [[btn("📤 Скачать копию настроек", f"cfg:{c}:bkd")], footer(c, "more")]
    return text, InlineKeyboardMarkup(rows)


# ---------------------------------------------------------------- управление чатами (лс)

def bot_admin_private(func):
    @functools.wraps(func)
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE):
        if update.effective_chat.type != ChatType.PRIVATE:
            return
        if not is_bot_admin(update.effective_user):
            await update.effective_message.reply_text(no_access_text(update.effective_user))
            return
        await func(update, context)

    return wrapper


# ---------------------------------------------------------------- подключение чатов из лички

async def storage_know_chat(chat_id: int, title: str):
    """Запоминает группу, где бот состоит, чтобы её можно было подключить кнопкой в личке."""
    known_chats[chat_id] = title
    if pool is not None:
        spawn(db_exec(
            "INSERT INTO known_chats (chat_id, title) VALUES ($1, $2) "
            "ON CONFLICT (chat_id) DO UPDATE SET title = EXCLUDED.title", chat_id, title,
        ))
    else:
        save_file()


async def storage_forget_chat(chat_id: int):
    known_chats.pop(chat_id, None)
    if pool is not None:
        spawn(db_exec("DELETE FROM known_chats WHERE chat_id = $1", chat_id))
    else:
        save_file()


async def remember_chat(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Любое сообщение в группе: запоминаем чат и следим за переименованием уже подключённых."""
    chat = update.effective_chat
    if not chat or chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
        return
    title = chat.title or str(chat.id)
    if known_chats.get(chat.id) != title:
        await storage_know_chat(chat.id, title)
    if chat.id in allowed_chats and allowed_chats[chat.id] != title:
        await storage_add_chat(chat.id, title)  # название чата изменилось — обновляем в списке


async def bot_rights_note(bot, chat_id: int) -> str:
    """Предупреждение, если у бота в чате нет нужных прав."""
    try:
        me = await bot.get_chat_member(chat_id, bot.id)
    except Exception:
        return ""
    if me.status != ChatMemberStatus.ADMINISTRATOR:
        return ("\n\n⚠️ Бот пока не админ группы. Сделайте его админом с правами: удалять сообщения, "
                "блокировать пользователей, закреплять сообщения, иначе защита не заработает.")
    names = {"can_delete_messages": "удаление сообщений", "can_restrict_members": "блокировка пользователей",
             "can_pin_messages": "закрепление сообщений"}
    missing = [n for k, n in names.items() if getattr(me, k, None) is False]
    return ("\n\n⚠️ Не хватает прав: " + ", ".join(missing) + ".") if missing else ""


async def on_my_chat_member(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Бота добавили в группу или убрали из неё."""
    cm = update.my_chat_member
    chat = cm.chat
    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
        return
    status = cm.new_chat_member.status
    if status in (ChatMemberStatus.MEMBER, ChatMemberStatus.ADMINISTRATOR):
        title = chat.title or str(chat.id)
        await storage_know_chat(chat.id, title)
        # админ бота добавил бота — сразу предлагаем подключить чат
        if chat.id not in allowed_chats and is_bot_admin(cm.from_user):
            try:
                await context.bot.send_message(
                    cm.from_user.id,
                    f"Меня добавили в чат «{title}». Подключить его к защите и играм?",
                    reply_markup=InlineKeyboardMarkup([[btn("✅ Подключить чат", f"ac:{chat.id}")]]),
                )
            except Exception as e:
                log.info("не удалось написать админу о новом чате (нужно нажать Start у бота): %s", e)
    elif status in (ChatMemberStatus.LEFT, ChatMemberStatus.BANNED):
        await storage_forget_chat(chat.id)


async def add_chat_by_id(bot, chat_id: int):
    """Подключает чат. -> (текст ответа, получилось ли найти чат)."""
    try:
        target = await bot.get_chat(chat_id)
    except Exception:
        return "Не вижу этот чат. Бот точно добавлен в группу?", False
    if target.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
        return "Это не группа.", False
    title = target.title or str(target.id)
    ok = await storage_add_chat(target.id, title)
    text = f"✅ Чат «{html.escape(title)}» подключён ({target.id}).\nНастройки: /settings"
    if not ok:
        text += "\n⚠️ Не удалось сохранить в базу, после перезапуска чат пропадёт."
    return text + await bot_rights_note(bot, target.id), True


async def on_addchat_choice(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_bot_admin(q.from_user):
        await q.answer("Только для админов бота.", show_alert=True)
        return
    m = re.fullmatch(r"ac:(-?\d+)", q.data or "")
    if not m:
        await q.answer()
        return
    text, found = await add_chat_by_id(context.bot, int(m.group(1)))
    if not found:
        await q.answer(text, show_alert=True)
        return
    await q.answer("Готово")
    await q.edit_message_text(text, parse_mode=ParseMode.HTML)


async def cmd_addchat(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/addchat: в личке — выбор чата кнопками (или /addchat ID, /addchat @имя); в группе — подключает эту группу."""
    chat, user, msg = update.effective_chat, update.effective_user, update.effective_message
    if not is_bot_admin(user):
        if chat.type == ChatType.PRIVATE:
            await msg.reply_text(no_access_text(user))
        return
    if chat.type in (ChatType.GROUP, ChatType.SUPERGROUP):
        text, _ = await add_chat_by_id(context.bot, chat.id)
        await msg.reply_text(text, parse_mode=ParseMode.HTML)
        return
    if chat.type != ChatType.PRIVATE:
        return
    if context.args:
        arg = context.args[0]
        ref = int(arg) if re.fullmatch(r"-?\d+", arg) else arg
        try:
            cid = (await context.bot.get_chat(ref)).id
        except Exception:
            await msg.reply_text("Не нашёл чат. Добавьте бота в группу и повторите /addchat без аргументов.")
            return
        text, _ = await add_chat_by_id(context.bot, cid)
        await msg.reply_text(text, parse_mode=ParseMode.HTML)
        return
    cands = [(cid, t) for cid, t in known_chats.items() if cid not in allowed_chats]
    if not cands:
        await msg.reply_text(
            "Новых групп не вижу.\n\n"
            "1. Добавьте бота в группу (лучше сразу админом).\n"
            "2. Напишите там любое сообщение или команду, затем снова /addchat здесь.\n\n"
            "Или подключите по ID/имени: /addchat -1001234567890 или /addchat @имя_группы.\n"
            "Уже подключённые чаты: /chats"
        )
        return
    rows = [[btn(f"💬 {t[:40]}", f"ac:{cid}")] for cid, t in cands[:50]]
    await msg.reply_text("Какой чат подключить?", reply_markup=InlineKeyboardMarkup(rows))


@bot_admin_private
async def cmd_chats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not allowed_chats:
        await update.message.reply_text("Список чатов пуст. Добавьте: /addchat id")
        return
    lines = [f"{i}. {title} ({cid})" for i, (cid, title) in enumerate(allowed_chats.items(), 1)]
    await update.message.reply_text("Разрешённые чаты:\n" + "\n".join(lines) + "\n\nУдалить: /delchat номер или id")


@bot_admin_private
async def cmd_delchat(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.message
    if not context.args or not re.fullmatch(r"-?\d+", context.args[0]):
        await msg.reply_text("Использование: /delchat номер_из_списка или id чата")
        return
    n = int(context.args[0])
    if n in allowed_chats:
        chat_id = n
    elif 1 <= n <= len(allowed_chats):
        chat_id = list(allowed_chats)[n - 1]
    else:
        await msg.reply_text("Такого чата нет в списке. Смотрите /chats")
        return
    title = allowed_chats[chat_id]
    ok = await storage_del_chat(chat_id)
    games.pop(chat_id, None)
    pending.difference_update({p for p in pending if p[0] == chat_id})
    text = f"🗑 Удалён: {title} ({chat_id})"
    if not ok:
        text += "\n⚠️ Не удалось удалить из базы."
    await msg.reply_text(text)


# ---------------------------------------------------------------- кнопка

async def on_join(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    chat_id = q.message.chat_id
    if chat_id not in allowed_chats:
        await q.answer()
        return
    game = games.get(chat_id)
    if not game or q.message.message_id != game["msg_id"]:
        await q.answer("Эта игра уже завершена.", show_alert=True)
        return
    if game["closed"]:
        await q.answer("Список закрыт.", show_alert=True)
        return
    user = q.from_user
    key, label = user_key_label(user)
    await track_user(user)
    if black_entry(key, user.id):
        await q.answer(black_message(label, True), show_alert=True)
        return

    if game["type"] == "roulette":
        lim = roulette_add(game, key, label)
        if lim:
            await q.answer("Вы уже в списке." if lim == 1 else f"Лимит записей: {lim}.", show_alert=True)
            return
        await q.answer("Вы записаны ✅")
        await refresh(context.bot, chat_id, game)
        return

    # бинго
    if key in game["banned"]:
        await q.answer("Вы исключены из игры.", show_alert=True)
        return
    err = bingo_prompt_error(game, key)
    if err:
        await q.answer(err, show_alert=True)
        return
    await q.answer()
    await prompt_numbers(context, chat_id, user, game)


# ---------------------------------------------------------------- сообщения в группе

async def on_group_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = update.effective_message
    if update.effective_chat.id not in allowed_chats:
        return
    game = games.get(update.effective_chat.id)
    if not game or not msg or not msg.text or msg.from_user is None:
        return  # игры нет — бот молчит
    text = msg.text.strip()
    if game["type"] == "roulette":
        await roulette_text(update, context, game, text)
    else:
        await bingo_text(update, context, game, text)


async def roulette_text(update, context, game, text):
    m = re.fullmatch(r"@(\w{3,})?", text)
    if not m:
        return
    msg = update.effective_message
    chat_id = update.effective_chat.id
    if game["closed"]:
        await msg.reply_text("Список закрыт.")
        return
    name = m.group(1)
    if name:
        key, label = "@" + name.lower(), "@" + name
    else:
        key, label = user_key_label(msg.from_user)
    if black_entry(key, self_uid(msg.from_user, key)):
        own = key == user_key_label(msg.from_user)[0]
        await msg.reply_text(black_message(label, own), parse_mode=ParseMode.HTML)
        return
    lim = roulette_add(game, key, label)
    if lim:
        txt = f"{label} уже в списке." if lim == 1 else f"{label}: лимит записей ({lim}) исчерпан."
        await msg.reply_text(txt, parse_mode=ParseMode.HTML)
        return
    await refresh(context.bot, chat_id, game)


async def bingo_text(update, context, game, text):
    msg = update.effective_message
    chat_id = update.effective_chat.id
    user = msg.from_user

    # «бинго» — проверка выигрыша
    if re.fullmatch(r"(бинго|bingo)\W*", text.lower()):
        await bingo_claim(update, context, game)
        return

    tokens = text.split()
    if not tokens:
        return
    uid = (chat_id, user.id)
    reply = msg.reply_to_message
    to_bot = bool(reply and reply.from_user and reply.from_user.id == context.bot.id)
    plausible = len(tokens) in (BINGO_COUNT, BINGO_COUNT + 1)

    # числа без «@»: после кнопки или ответом на сообщение бота
    if all(is_num(t) for t in tokens) and (uid in pending or to_bot):
        key, label = user_key_label(user)
        if black_entry(key, user.id):
            pending.discard(uid)
            await msg.reply_text(black_message(label, True), parse_mode=ParseMode.HTML)
            return
        top = is_top(game, key)
        if game["closed"]:
            pending.discard(uid)
            if plausible:
                await msg.reply_text("Список закрыт.")
            return
        nums = parse_numbers(tokens, top)
        if nums is None:
            if uid in pending or plausible:
                await msg.reply_text(numbers_hint(top))
            return
        if key in game["banned"]:
            pending.discard(uid)
            await msg.reply_text("Вы исключены из игры.")
            return
        err = bingo_limit_error(game, key, nums)
        if err:
            pending.discard(uid)
            await msg.reply_text(f"{label}: {err}", parse_mode=ParseMode.HTML)
            return
        register_bingo(game, key, label, nums)
        pending.discard(uid)
        await refresh(context.bot, chat_id, game)
        return

    # @ 1 2 3 4 5  и  @юзер 1 2 3 4 5
    if not re.fullmatch(r"@\w*", tokens[0]):
        return
    rest = tokens[1:]
    if rest and not all(is_num(t) for t in rest):
        return  # обычное сообщение с упоминанием — не трогаем
    name = tokens[0][1:]

    if game["closed"]:
        await msg.reply_text("Список закрыт.")
        return

    if name:
        key, label = "@" + name.lower(), "@" + name
    else:
        key, label = user_key_label(user)

    if not rest:
        if name:
            return  # "@юзер" без чисел игнорируем
        if black_entry(key, user.id):
            await msg.reply_text(black_message(label, True), parse_mode=ParseMode.HTML)
            return
        if key in game["banned"]:
            await msg.reply_text("Вы исключены из игры.")
            return
        err = bingo_prompt_error(game, key)
        if err:
            await msg.reply_text(err)
            return
        await prompt_numbers(context, chat_id, user, game)
        return

    if black_entry(key, self_uid(user, key)):
        own = key == user_key_label(user)[0]
        await msg.reply_text(black_message(label, own), parse_mode=ParseMode.HTML)
        return
    top = is_top(game, key)
    nums = parse_numbers(rest, top)
    if nums is None:
        await msg.reply_text(numbers_hint(top))
        return
    if key in game["banned"]:
        await msg.reply_text("Этот игрок исключён из игры.")
        return
    err = bingo_limit_error(game, key, nums)
    if err:
        await msg.reply_text(f"{label}: {err}", parse_mode=ParseMode.HTML)
        return
    register_bingo(game, key, label, nums)
    await refresh(context.bot, chat_id, game)


async def bingo_claim(update, context, game):
    """Игрок написал «бинго»: проверяем, выпали ли его числа (все 5, а у карточки из 6 — любые 5)."""
    msg = update.effective_message
    chat_id = update.effective_chat.id
    user = update.effective_user
    if user is None:
        return
    key, _ = user_key_label(user)
    if not game["closed"]:
        await msg.reply_text("Список ещё не закрыт — рано кричать «бинго» 🙂")
        return
    if key in game["banned"]:
        await msg.reply_text("Вы исключены из игры.")
        return
    player = game["players"].get(key)
    if not player:
        await msg.reply_text("Вас нет в списке.")
        return
    drawn = game["drawn_set"]
    hits = sum(1 for n in player["numbers"] if n in drawn)
    if hits >= BINGO_COUNT:
        marks = " ".join(f"{n}{'✅' if n in drawn else '❌'}" for n in player["numbers"])
        await msg.reply_text(
            f"{player['label']}: {marks}\n⏳ Ожидайте проверки администратора.",
            parse_mode=ParseMode.HTML,
        )
        return
    player["strikes"] += 1
    if player["strikes"] >= MAX_STRIKES:
        del game["players"][key]
        game["banned"].add(key)
        await msg.reply_text(
            f"{player['label']}, не обманывайте! Фальш {MAX_STRIKES}/{MAX_STRIKES} — "
            f"вы исключены из игры. 🚫",
            parse_mode=ParseMode.HTML,
        )
    else:
        await msg.reply_text(
            f"{player['label']}, не обманывайте! Фальш {player['strikes']}/{MAX_STRIKES}",
            parse_mode=ParseMode.HTML,
        )
    await refresh(context.bot, chat_id, game)


# ---------------------------------------------------------------- веб-сервер и самопинг для Render

async def health(request):
    return web.Response(text="OK")


async def self_ping():
    if not SELF_URL:
        log.info("RENDER_EXTERNAL_URL не задан, самопинг выключен")
        return
    async with httpx.AsyncClient(timeout=20) as client:
        while True:
            await asyncio.sleep(PING_INTERVAL)
            try:
                r = await client.get(SELF_URL)
                log.info("self-ping %s", r.status_code)
            except Exception as e:
                log.warning("self-ping failed: %s", e)


async def main():
    if not ADMIN_IDS:
        log.warning("ADMIN_IDS не задан — /addchat и /top будут недоступны")
    app = Application.builder().token(TOKEN).build()

    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("games", cmd_games))
    app.add_handler(CommandHandler("backup", cmd_backup))
    app.add_handler(CommandHandler("restore", cmd_restore))
    app.add_handler(CommandHandler("bingo", cmd_bingo))
    app.add_handler(CommandHandler("close", cmd_close))
    app.add_handler(CommandHandler("random", cmd_random))
    app.add_handler(CommandHandler("line", cmd_line))
    app.add_handler(CommandHandler("check", cmd_check))
    app.add_handler(CommandHandler("stopgame", cmd_stopgame))
    app.add_handler(CommandHandler(["delplayer", "out"], cmd_delplayer))
    app.add_handler(CommandHandler("vtop", cmd_vtop))
    app.add_handler(CommandHandler("top", cmd_top))
    app.add_handler(CommandHandler("untop", cmd_untop))
    app.add_handler(CommandHandler("tops", cmd_tops))
    app.add_handler(CommandHandler("adolg", cmd_adolg))
    app.add_handler(CommandHandler("ddolg", cmd_ddolg))
    app.add_handler(CommandHandler("dolg", cmd_dolg))
    app.add_handler(CommandHandler("ablack", cmd_ablack))
    app.add_handler(CommandHandler("dblack", cmd_dblack))
    app.add_handler(CommandHandler("black", cmd_black))
    app.add_handler(CommandHandler("atrigger", cmd_atrigger))
    app.add_handler(CommandHandler("dtrigger", cmd_dtrigger))
    app.add_handler(CommandHandler("triggers", cmd_triggers))
    app.add_handler(CommandHandler("ban", cmd_ban))
    app.add_handler(CommandHandler("unban", cmd_unban))
    app.add_handler(CommandHandler("kick", cmd_kick))
    app.add_handler(CommandHandler("mute", cmd_mute))
    app.add_handler(CommandHandler("unmute", cmd_unmute))
    app.add_handler(CommandHandler("warn", cmd_warn))
    app.add_handler(CommandHandler("unwarn", cmd_unwarn))
    app.add_handler(CommandHandler("warns", cmd_warns))
    app.add_handler(CommandHandler("free", cmd_allowlink))
    app.add_handler(CommandHandler(["unfree", "denylink"], cmd_denylink))
    app.add_handler(CommandHandler("links", cmd_links))
    app.add_handler(CommandHandler("antilink", cmd_antilink))
    app.add_handler(CommandHandler("addword", cmd_addword))
    app.add_handler(CommandHandler("delword", cmd_delword))
    app.add_handler(CommandHandler("words", cmd_words))
    app.add_handler(CommandHandler("protect", cmd_protect))
    app.add_handler(CommandHandler("who", cmd_who))
    app.add_handler(CommandHandler("rules", cmd_rules))
    app.add_handler(CommandHandler("report", cmd_report))
    app.add_handler(CommandHandler("settings", cmd_settings))
    app.add_handler(CommandHandler("tag", cmd_tag))
    app.add_handler(CommandHandler("untag", cmd_untag))
    app.add_handler(CommandHandler("admintag", cmd_admintag))
    app.add_handler(CommandHandler("unadmintag", cmd_unadmintag))
    app.add_handler(CommandHandler("addchat", cmd_addchat))
    app.add_handler(CommandHandler("delchat", cmd_delchat))
    app.add_handler(CommandHandler("chats", cmd_chats))
    app.add_handler(CallbackQueryHandler(on_join, pattern="^join$"))
    app.add_handler(CallbackQueryHandler(on_game_choice, pattern="^game:"))
    app.add_handler(CallbackQueryHandler(on_trigger_choice, pattern="^tg:"))
    app.add_handler(CallbackQueryHandler(on_cfg, pattern="^cfg:"))
    app.add_handler(CallbackQueryHandler(on_captcha, pattern="^cap:"))
    app.add_handler(CallbackQueryHandler(on_join_decision, pattern="^jr:"))
    app.add_handler(CallbackQueryHandler(on_restore_choice, pattern="^rs:"))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND & filters.ChatType.PRIVATE, on_private_text))
    app.add_handler(MessageHandler(
        (filters.PHOTO | filters.ANIMATION | filters.VIDEO | filters.Document.ALL | filters.Sticker.ALL)
        & filters.ChatType.PRIVATE,
        on_private_media,
    ))
    app.add_handler(
        MessageHandler(filters.TEXT & ~filters.COMMAND & filters.ChatType.GROUPS, on_group_text)
    )

    # триггеры — отдельная группа обработчиков, работает параллельно с играми
    app.add_handler(
        MessageHandler(
            (filters.TEXT | filters.CAPTION) & ~filters.COMMAND & filters.ChatType.GROUPS,
            on_trigger,
        ),
        group=1,
    )

    # вход и выход участников: приветствие, капча, бот-страж
    app.add_handler(
        MessageHandler(
            filters.StatusUpdate.NEW_CHAT_MEMBERS | filters.StatusUpdate.LEFT_CHAT_MEMBER, on_members
        ),
        group=-2,
    )
    app.add_handler(ChatJoinRequestHandler(on_join_request))
    # защитник: проверка сообщений — раньше игр и триггеров
    app.add_handler(MessageHandler(filters.ChatType.GROUPS, remember_chat), group=-2)
    app.add_handler(MessageHandler(filters.ChatType.GROUPS, on_moderation), group=-1)
    app.add_handler(ChatMemberHandler(on_my_chat_member, ChatMemberHandler.MY_CHAT_MEMBER))
    app.add_handler(CallbackQueryHandler(on_addchat_choice, pattern="^ac:"))

    # веб-сервер поднимаем первым, чтобы Render сразу увидел открытый порт
    web_app = web.Application()
    web_app.router.add_get("/", health)
    web_app.router.add_get("/health", health)
    runner = web.AppRunner(web_app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()

    await init_storage()

    async with app:
        await app.start()
        await app.updater.start_polling(drop_pending_updates=True)
        ping_task = asyncio.create_task(self_ping())
        night_task = asyncio.create_task(night_loop(app.bot))
        rm_task = asyncio.create_task(rm_loop(app.bot))
        backup_task = asyncio.create_task(backup_loop(app.bot)) if AUTO_BACKUP else None
        log.info("Бот запущен")
        try:
            await asyncio.Event().wait()
        finally:
            ping_task.cancel()
            night_task.cancel()
            rm_task.cancel()
            if backup_task:
                backup_task.cancel()
            await app.updater.stop()
            await app.stop()
            await runner.cleanup()
            if pool is not None:
                await pool.close()


if __name__ == "__main__":
    asyncio.run(main())
