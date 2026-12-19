"""Durable single-use evaluation rounds owned by the host, outside candidate programs."""
from contextlib import closing
import json
from pathlib import Path
import sqlite3

from core.math import Diagnostic, identity, loads

REPORT = "orproof.round.v1"


class Round:
    def __init__(self, file, name, experiment):
        if type(name) is not str or not name.strip():
            raise Diagnostic("E_NAME", "/round", "nonempty round name", name)
        self.file, self.name, self.experiment = Path(file), name, experiment
        self.scope = identity(REPORT, [name, experiment.scope])

    def _read(self, create=False):
        if not create and not self.file.is_file():
            raise Diagnostic("E_ROUND", "/round", "registered round", self.name)
        with closing(sqlite3.connect(self.file)) as db, db:
            if create:
                db.execute("CREATE TABLE IF NOT EXISTS rounds (name TEXT PRIMARY KEY, scope TEXT NOT NULL, "
                           "stage TEXT NOT NULL, decision TEXT, outcome TEXT)")
                db.execute("INSERT OR IGNORE INTO rounds VALUES (?, ?, 'training', NULL, NULL)",
                           (self.name, self.scope))
            row = db.execute("SELECT scope, stage, decision, outcome FROM rounds WHERE name=?",
                             (self.name,)).fetchone()
        if not row:
            raise Diagnostic("E_ROUND", "/round", "registered round", self.name)
        if row[0] != self.scope:
            raise Diagnostic("E_SCOPE", "/round", "original task, patches, data and evaluation policy", self.name)
        return row[1], loads(row[2]) if row[2] else None, loads(row[3]) if row[3] else None

    def _transition(self, before, after, frozen, result=None):
        with closing(sqlite3.connect(self.file)) as db, db:
            updated = db.execute("UPDATE rounds SET stage=?, decision=?, outcome=? "
                                 "WHERE name=? AND scope=? AND stage=?",
                                 (after, json.dumps(frozen), json.dumps(result) if result else None,
                                  self.name, self.scope, before))
            if updated.rowcount != 1:
                raise Diagnostic("E_ROUND", "/stage", before, "concurrent or repeated transition")

    def _report(self, frozen, result=None, *, replayed=False):
        return dict(schema=REPORT, round=self.name, scope=self.scope, replayed=replayed,
                    status=result["status"] if result else frozen["outcome"],
                    freeze=frozen, evaluation=result)

    def _consume(self, frozen, revisions, load_inputs):
        # No held-out file is opened until the verified choice has been committed.
        instances = self.experiment.inputs(load_inputs())
        # Commit before executing. A crash after this point leaves a spent round.
        self._transition("frozen", "evaluating", frozen)
        outcome = self.experiment._evaluate(frozen, revisions, instances)
        self._transition("evaluating", "closed", frozen, outcome)
        return self._report(frozen, outcome)

    def start(self, load_inputs=None):
        stage, _, _ = self._read(create=True)
        if stage != "training":
            raise Diagnostic("E_ROUND", "/stage", "new or interrupted training", stage)
        frozen, revisions = self.experiment.freeze()
        stage = "frozen" if frozen["selected"] else "stopped"
        self._transition("training", stage, frozen)
        if load_inputs is None or stage == "stopped":
            return self._report(frozen)
        return self._consume(frozen, revisions, load_inputs)

    def evaluate(self, load_inputs):
        stage, saved, _ = self._read()
        if stage != "frozen":
            raise Diagnostic("E_ROUND", "/stage", "frozen", stage)
        frozen, revisions = self.experiment.freeze(saved)
        return self._consume(frozen, revisions, load_inputs)

    def replay(self):
        stage, saved, result = self._read()
        if stage not in ("closed", "frozen", "stopped"):
            raise Diagnostic("E_ROUND", "/stage", "complete record", stage)
        frozen, revisions = self.experiment.freeze(saved)
        expected = ("closed" if result is not None else "frozen") if frozen["selected"] else "stopped"
        if stage != expected or (result is not None and stage != "closed"):
            raise Diagnostic("E_EVIDENCE", "/stage", expected, stage)
        if stage == "closed":
            if type(result) is not dict or result.get("freeze") != frozen["id"]:
                raise Diagnostic("E_EVIDENCE", "/evaluation", "bound result", "mismatch")
            instances = self.experiment.inputs(result.get("inputs"))
            checked = self.experiment._evaluate(frozen, revisions, instances)
            if identity(REPORT, result) != identity(REPORT, checked):
                raise Diagnostic("E_EVIDENCE", "/evaluation", "identical replay", "mismatch")
        return self._report(frozen, result, replayed=True)
