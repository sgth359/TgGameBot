IstockBot — Turso HTTP driver

Причина обновления:
Старый libsql-client использовал WebSocket/Hrana. Этот транспорт для Turso Cloud устарел; в актуальном драйвере используется turso_serverless по HTTP.

Render Environment:
DATABASE_URL=libsql://<database-host>.turso.io
TURSO_AUTH_TOKEN=<database-auth-token>
BOT_TOKEN=<telegram-bot-token>

Остальные переменные бота (ADMIN_IDS, ALLOWED_CHATS и т.п.) оставьте без изменений.

Что сделать:
1. Заменить bot.py и requirements.txt файлами из архива.
2. В Render выполнить Clear build cache & deploy (или обычный Manual Deploy после обновления зависимостей).
3. Проверить, что DATABASE_URL — именно URL из `turso db show <database> --url`, без токена в строке.
4. Проверить, что TURSO_AUTH_TOKEN — свежий database auth token именно от этой базы.

Новый драйвер работает по HTTP, а не WebSocket. SQL-схема и игровые обработчики не переписывались.

Важно: соединение с реальной базой здесь не проверялось — для этого нужны ваши URL и токен. Не присылайте токен в чат или логи.
