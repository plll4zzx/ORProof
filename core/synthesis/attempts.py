"""Charge host work before execution. Restore by rechecking a deterministic prefix."""
from pathlib import Path
from copy import deepcopy
import re
from secrets import token_hex
import sqlite3
from contextlib import closing

from core.math import Diagnostic, fields, identity, loads
from core.verified_journal import VerifiedJournal, checkpoint


def _require(ok, reason):
    if not ok:
        raise Diagnostic("E_EVIDENCE", "/session", reason, "mismatch")


class Attempts:
    """One instance per invocation. No value or proof is loaded from the journal."""

    def __init__(self, state, manifest, budget, *, expected=None, inspect=False):
        if type(budget) is not int or budget < 1:
            raise Diagnostic("E_BUDGET", "/budget", "positive fixed attempt limit", budget)
        path = Path(state)
        if expected is None and not inspect:
            try:
                path.touch(exist_ok=False)
            except FileExistsError as exc:
                raise Diagnostic("E_STALE", "/state", "new file or host checkpoint", "exists") from exc
            run = token_hex(16)
        else:
            # VerifiedJournal creates tables on first use. Never let a restore
            # turn an empty file into a fresh budget.
            try:
                uri = path.resolve().as_uri()+"?mode=ro"
                with closing(sqlite3.connect(uri, uri=True)) as db:
                    db.execute("SELECT seq FROM events LIMIT 1")
                    _require(db.execute("SELECT id FROM checkpoint WHERE id=1").fetchone(), "checkpoint")
                    row = db.execute("SELECT manifest FROM host WHERE id=1 AND length(manifest)<=65536").fetchone()
                    _require(row and type(row[0]) is str, "existing host")
                    saved = loads(row[0])
                    run = saved.get("run") if type(saved) is dict else None
                    _require(type(run) is str and re.fullmatch("[0-9a-f]{32}", run), "session identity")
            except sqlite3.Error as exc:
                raise Diagnostic("E_JOURNAL", "/state", "initialized journal", type(exc).__name__) from exc
        self.journal = VerifiedJournal(path, dict(schema="orproof.attempts.v1", owner=manifest,
                                                  budget=budget, run=run))
        self.budget = budget
        self.spent = self.index = 0
        self.completed = []
        self.history = []
        self.pending = self.active = None
        self.inspect = inspect
        self.head = self.journal.scope
        self.journal.rebuild(2*budget, 2048, self._transition, expected=expected)
        self.prefix = len(self.completed)
        self.initial = self.spent
        self.limit = None

    def _transition(self, command):
        op = command.get("op")
        if op == "start":
            fields(command, "/start", ("op", "kind", "name", "key"))
            _require(self.spent < self.budget and command["kind"] in ("rule", "generator")
                     and type(command["name"]) is str and 0 < len(command["name"]) <= 256,
                     "authorized attempt within budget")
            _require(self.pending is None or self.pending == command, "retry the interrupted attempt")
            if self.pending is not None:
                self.history[-1]["status"] = "interrupted"
            self.spent += 1
            self.pending = command
            self.history.append(dict(ordinal=self.spent, kind=command["kind"], name=command["name"],
                                     input=command["key"], status="pending"))
        elif op == "finish":
            fields(command, "/finish", ("op", "status", "key"))
            _require(self.pending is not None, "matching start")
            valid = ("generated",) if self.pending["kind"] == "generator" else ("proved", "unknown", "rejected")
            _require(command["status"] in valid, "known attempt outcome")
            self.completed.append((self.pending, command))
            self.history[-1].update(status=command["status"], output=command["key"])
            self.pending = None
        else:
            raise Diagnostic("E_JOURNAL", "/session", "start or finish", "unknown event")
        _require(type(command["key"]) is str and re.fullmatch("[0-9a-f]{64}", command["key"]),
                 "content digest")
        self.head = identity("attempt.transition", [self.head, command])
        return self.head, dict(spent=self.spent, completed=len(self.completed))

    def _append(self, command):
        head, result = self._transition(command)
        token = checkpoint(self.journal.end[1], command, head, result)
        self.journal.commit(command, head, result, token)

    def begin(self, kind, name, inputs):
        _require(not self.inspect and self.active is None and self.limit is not None
                 and self.index < self.limit, "single operation within the requested increment")
        start = dict(op="start", kind=kind, name=name, key=identity("attempt.input", inputs))
        if self.index < self.prefix:
            _require(start == self.completed[self.index][0], "identical prefix operation")
        else:
            self._append(start)
        self.active = start

    def finish(self, status, evidence):
        _require(self.active is not None, "active operation")
        end = dict(op="finish", status=status, key=identity("attempt.output", evidence))
        if self.index < self.prefix:
            _require(end == self.completed[self.index][1], "independently reproduced outcome")
        else:
            self._append(end)
        self.active = None
        self.index += 1

    def snapshot(self):
        with self.journal._connect() as db:
            _require(self.journal._tail(db) == self.journal.end, "unchanged checkpoint")
        return dict(scope=self.journal.scope, checkpoint=self.journal.end[1], limit=self.budget,
                    spent=self.spent, remaining=self.budget-self.spent, completed=len(self.completed),
                    interrupted=self.spent-len(self.completed), pending=self.pending is not None,
                    rechecked=min(self.index, self.prefix), charged=self.spent-self.initial,
                    history=deepcopy(self.history))

    def advance(self, run, steps=None):
        if self.inspect:
            return dict(status="inspected", session=self.snapshot())
        if steps is not None and (type(steps) is not int or steps < 1):
            raise Diagnostic("E_BUDGET", "/steps", "positive attempt increment", steps)
        capacity = min(steps or self.budget, self.budget-self.spent)
        _require(self.limit is None, "single invocation per checkpoint")
        self.limit = self.prefix+capacity
        report = run(self.limit, self)
        _require(self.active is None and self.prefix <= self.index == report["spent"] <= self.prefix+capacity,
                 "complete prefix and accounted operations")
        return dict(report, session=self.snapshot())
