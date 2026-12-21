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


class SingleOpenRound(Round):
    """Reserve the only input read before calling the host loader, even on failure.

    This is a separate protocol from public fixture evaluation, which allows a
    mistyped input to be corrected. Storage, identities and access outside this
    ledger remain under the responsibility of the evaluator.
    """
    PROTOCOL = "orproof.single-open.v1"

    def __init__(self, file, name, experiment):
        super().__init__(file, name, experiment)
        self.scope = identity(self.PROTOCOL, [name, experiment.scope])

    def _pin(self, frozen):
        return identity(self.PROTOCOL, [self.scope, frozen])

    def _report(self, frozen, result=None, *, replayed=False):
        report = super()._report(frozen, result, replayed=replayed)
        report.update(protocol=self.PROTOCOL, pin=self._pin(frozen), independent_access="unverified")
        return report

    def start(self, load_inputs=None):
        if load_inputs is not None:
            raise Diagnostic("E_SCOPE", "/stage", "freeze and retain the pin before evaluation", "combined")
        return super().start()

    def _pinned(self, expected, allowed):
        stage, saved, outcome = self._read()
        if stage not in allowed:
            raise Diagnostic("E_ROUND", "/stage", allowed, stage)
        if type(saved) is not dict or self._pin(saved) != expected:
            raise Diagnostic("E_EVIDENCE", "/pin", "independently retained selection", "mismatch")
        if stage != "closed" and outcome is not None:
            raise Diagnostic("E_EVIDENCE", "/evaluation", "empty before evaluation", "unexpected")
        return saved

    def evaluate(self, load_inputs, *, expected):
        saved = self._pinned(expected, ("frozen",))
        frozen, revisions = self.experiment.freeze(saved)
        if self._pin(frozen) != expected or not frozen["selected"]:
            raise Diagnostic("E_EVIDENCE", "/freeze", "reconstructed nonempty choice", "mismatch")
        # Commit before any external read. A hard interruption leaves a spent
        # 'opening' or 'evaluating' record. Competing requests cannot call the loader.
        self._transition("frozen", "opening", frozen)
        stage = "opening"
        try:
            instances = self.experiment.inputs(load_inputs())
            self._transition("opening", "evaluating", frozen)
            stage = "evaluating"
            result = self.experiment._evaluate(frozen, revisions, instances)
        except Exception as exc:
            self._transition(stage, "failed", frozen, dict(status="failed", phase=stage))
            raise Diagnostic("E_ROUND", "/"+stage, "single successful attempt", "failed") from exc
        self._transition("evaluating", "closed", frozen, result)
        return self._report(frozen, result)

    def replay(self, *, expected):
        self._pinned(expected, ("closed", "frozen", "stopped"))
        report = super().replay()
        if report["pin"] != expected:
            raise Diagnostic("E_EVIDENCE", "/pin", "original choice", "mismatch")
        return report

    def audit(self, *, expected):
        """Expose failures and interruptions without reopening data or disclosing inputs."""
        stage, saved, outcome = self._read()
        if type(saved) is not dict or self._pin(saved) != expected:
            raise Diagnostic("E_EVIDENCE", "/pin", "original choice", "mismatch")
        if stage not in ("frozen", "stopped", "opening", "evaluating", "failed", "closed"):
            raise Diagnostic("E_ROUND", "/stage", "known stage", "unknown")
        if (stage == "stopped") != (not saved.get("selected")):
            raise Diagnostic("E_EVIDENCE", "/selection", "selection matches stage", "invalid")
        if stage == "closed":
            if type(outcome) is not dict or outcome.get("freeze") != saved.get("id"):
                raise Diagnostic("E_EVIDENCE", "/evaluation", "bound outcome", "invalid")
        elif stage != "failed" and outcome is not None:
            raise Diagnostic("E_EVIDENCE", "/evaluation", "no outcome yet", "unexpected")
        phase = None
        if stage == "failed":
            if outcome not in (dict(status="failed", phase="opening"), dict(status="failed", phase="evaluating")):
                raise Diagnostic("E_EVIDENCE", "/failure", "failure stage", "invalid")
            phase = outcome["phase"]
        return dict(protocol=self.PROTOCOL, round=self.name, scope=self.scope, pin=expected,
                    stage=stage, failed_phase=phase, spent=stage not in ("frozen", "stopped"),
                    independent_access="unverified", acceptance="open")
