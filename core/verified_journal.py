"""Deterministic command replay with a checked tail and optional external checkpoint."""

from core.journal import Journal, _json
from core.math import Diagnostic, identity


def checkpoint(previous, command, head, result):
    return identity("agent.checkpoint.v1", [previous,command,head,result])


class VerifiedJournal(Journal):
    def __init__(self, path, manifest):
        super().__init__(path,manifest)
        with self._connect() as db:
            db.execute("CREATE TABLE IF NOT EXISTS checkpoint "
                       "(id INTEGER PRIMARY KEY, seq INTEGER NOT NULL, token TEXT NOT NULL)")
            if not db.execute("SELECT 1 FROM events LIMIT 1").fetchone():
                db.execute("INSERT OR IGNORE INTO checkpoint VALUES (1,0,?)",(self.scope,))
            self.end = self._tail(db)

    def _tail(self, db):
        self._verify(db)
        row = db.execute("SELECT seq,token FROM checkpoint WHERE id=1").fetchone()
        count,last = db.execute("SELECT COUNT(*),COALESCE(MAX(seq),0) FROM events").fetchone()
        if not row or row[0]!=count or count!=last or type(row[1]) is not str or len(row[1])!=64:
            raise Diagnostic("E_JOURNAL","/state","untruncated event sequence",count)
        return row

    def rebuild(self, limit, max_bytes, restore, expected=None):
        if expected is not None and expected!=self.end[1]:
            raise Diagnostic("E_STALE","/state/checkpoint",expected,self.end[1])
        token = self.scope
        for seq,(command,head) in enumerate(self.read(limit,max_bytes),1):
            if type(command) is not dict or "cursor" in command:
                raise Diagnostic("E_JOURNAL","/state/command","cursor-free transition",seq)
            new_head,result = restore(command)
            # Only compare the canonical reconstruction. Never parse or execute
            # a saved result, including any Lean or program text embedded in it.
            with self._connect() as db:
                same = db.execute("SELECT 1 FROM events WHERE seq=? AND result=?",
                                  (seq,_json(result))).fetchone()
            if head!=new_head or not same:
                raise Diagnostic("E_EVIDENCE","/state/events","identical replay",seq)
            token = checkpoint(token,command,head,result)
        with self._connect() as db:
            if (self.position,token)!=self.end or self._tail(db)!=self.end:
                raise Diagnostic("E_EVIDENCE","/state/checkpoint","consistent replay",self.position)
        return token

    def commit(self, command, head, result, token):
        with self._connect() as db:
            if self._tail(db)!=self.end:
                raise Diagnostic("E_STALE","/state","latest event cursor",self.position)
            seq = self.position+1
            db.execute("INSERT INTO events VALUES (?,?,?,?)",(seq,_json(command),head,_json(result)))
            db.execute("UPDATE checkpoint SET seq=?, token=? WHERE id=1",(seq,token))
        self.position = seq
        self.end = (seq,token)
