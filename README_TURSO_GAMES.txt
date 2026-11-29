Istock Games Bot — Turso / LibSQL
================================

Что изменено
------------
- Убран asyncpg / PostgreSQL (Neon).
- Подключение к Turso через turso_serverless по HTTP, без WebSocket.
- Сохранены таблицы и загрузка существующих данных из Turso.
- PostgreSQL-типы и setval заменены на SQLite/LibSQL AUTOINCREMENT.
- Сохранены резервное копирование/восстановление и транзакционная перезапись данных.

Файлы
-----
bot.py             — основной файл бота (заменить им старый bot.py)
requirements.txt    — зависимости

Переменные Render
-----------------
BOT_TOKEN            — токен Telegram-бота
DATABASE_URL         — libsql://имя-базы.turso.io
TURSO_AUTH_TOKEN     — токен доступа Turso

Вместо DATABASE_URL можно задать TURSO_DATABASE_URL.
Вместо TURSO_AUTH_TOKEN также принимаются TURSO_TOKEN или DATABASE_AUTH_TOKEN.
Остальные переменные (ADMIN_IDS, ALLOWED_CHATS, PORT и т. п.) оставьте как были.

Важно
-----
1. Если этот бот и другой ваш бот используют одну и ту же Turso-базу, у них могут
   совпасть имена таблиц (например, chats, tops, debts, triggers). Для независимых
   ботов создайте отдельную Turso database и укажите для этого бота её URL и токен.
2. Перед заменой сделайте резервную копию. Подключение к PostgreSQL само по себе
   не переносит данные из старой Neon-базы. Укажите существующую Turso-базу, если
   данные уже находятся там, либо отдельно импортируйте резервную копию.
3. Реальное подключение к вашей базе не проверялось: URL и токен не предоставлены.
   Локально проверены синтаксис Python и базовые операции адаптера на SQLite.

Деплой
------
Замените bot.py и requirements.txt, затем выполните Manual Deploy на Render.
Если зависимости кешируются, используйте Clear build cache & deploy.
