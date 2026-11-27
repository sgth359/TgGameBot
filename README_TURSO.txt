Istock Games Bot — Turso / LibSQL build

FILES
- bot.py: adapted bot source
- requirements.txt: Python dependencies, including libsql-client

RENDER ENVIRONMENT
1. DATABASE_URL = libsql://<your-database-host>.turso.io
   (The code also accepts TURSO_DATABASE_URL if DATABASE_URL is not set.)
2. TURSO_AUTH_TOKEN = <your Turso database auth token>
   (TURSO_TOKEN and DATABASE_AUTH_TOKEN are accepted as aliases.)
3. Keep BOT_TOKEN, ADMIN_IDS, ALLOWED_CHATS and the other existing environment
   variables unchanged.

IMPORTANT
- Do not put the Turso auth token in the source code or commit it to Git.
- Back up the Turso database before the first deployment.
- The schema initialization is non-destructive. It creates missing tables and
  columns. If the old triggers table has a global UNIQUE(phrase) index, it is
  rebuilt while copying its existing rows, then uniqueness is set per chat.
- This code does not automatically copy records from a separate PostgreSQL
  database or from a Render filesystem data.json into Turso. If the only copy
  of your current data is in either of those locations, export/attach that
  source before switching the live deployment.

CHECKS PERFORMED
- Python syntax compilation passed.
- A local SQLite/LibSQL-compatible smoke test passed for schema creation,
  data-preserving migration of a legacy global trigger uniqueness index,
  per-chat duplicate trigger phrases, and INSERT ... RETURNING.
- A live Turso connection was not tested because no database URL/token was
  supplied and this environment cannot install packages from the network.
