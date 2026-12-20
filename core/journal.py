"""Host-side event storage. Recovery reads commands only, never proof results."""
from contextlib import closing, contextmanager
import json
from pathlib import Path
import sqlite3

from core.math import Diagnostic, identity, loads


def _json(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


class Journal:
    def __init__(self, path, manifest):
        self.path = Path(path)
        self.scope = identity("agent-workspace.v1", manifest)
        self.position = 0
        with self._connect() as db:
            db.execute("CREATE TABLE IF NOT EXISTS host (id INTEGER PRIMARY KEY, manifest TEXT NOT NULL)")
            db.execute("CREATE TABLE IF NOT EXISTS events (seq INTEGER PRIMARY KEY, command TEXT NOT NULL, "
                       "head TEXT NOT NULL, result TEXT NOT NULL)")
            db.execute("INSERT OR IGNORE INTO host VALUES (1, ?)", (_json(manifest),))
            self._verify(db)

    @contextmanager
    def _connect(self):
        try:
            with closing(sqlite3.connect(self.path)) as db, db:
                db.execute("BEGIN IMMEDIATE")
                yield db
        except sqlite3.Error as exc:
            raise Diagnostic("E_JOURNAL", "/state", "available host journal", type(exc).__name__) from exc

    def _verify(self, db):
        row = db.execute("SELECT manifest FROM host WHERE id=1").fetchone()
        if not row or identity("agent-workspace.v1", loads(row[0])) != self.scope:
            raise Diagnostic("E_SCOPE", "/state", "identical host manifest", self.scope)

    def read(self, limit, max_bytes):
        with self._connect() as db:
            self._verify(db)
            size = db.execute("SELECT COUNT(*) FROM events").fetchone()[0]
            if size > limit:
                raise Diagnostic("E_BUDGET", "/state", limit, size)
            # ASCII JSON may use six bytes for a single escaped character.
            if db.execute("SELECT 1 FROM events WHERE length(command)>? OR length(head)!=64 LIMIT 1",
                          (6*max_bytes,)).fetchone():
                raise Diagnostic("E_EVIDENCE", "/state", "bounded commands and revision identities", size)
            events = db.execute("SELECT seq,command,head FROM events ORDER BY seq").fetchall()
        for index, (seq, command, head) in enumerate(events, 1):
            if seq != index or type(command) is not str or type(head) is not str:
                raise Diagnostic("E_JOURNAL", "/state", "ordered revision records", index)
            yield loads(command), head
        self.position = size

    def append(self, data, head, report):
        command = {k: v for k, v in data.items() if k != "cursor"}
        with self._connect() as db:
            self._verify(db)
            count, last = db.execute("SELECT COUNT(*),COALESCE(MAX(seq),0) FROM events").fetchone()
            if count != self.position or count != last:
                raise Diagnostic("E_STALE", "/state", self.position, last)
            db.execute("INSERT INTO events VALUES (?,?,?,?)",
                       (count+1, _json(command), head, _json(report)))
        self.position += 1
