"""Evaluator-managed exposure history for metered panels. Reservations survive failures."""
from contextlib import closing
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import sqlite3

from core.math import Vector, canonical, fields, identity
from core.wire import MODULE, REPORT
from .metered import MeteredComparison, MeteredPanel
from .paired import PLAN, PairedRound, refs, require
from .queue import FRESH

SCHEMA = "orproof.exposure.v1"
GENESIS = identity(SCHEMA, [])
MAX_SAMPLES = 100000


def signature(instance):
    """A conservative collision screen, not a mathematical equivalence relation on problems."""
    parts = []
    values = dict(instance.parameters)
    for d in instance.problem.params:
        v = values[d.name]
        if isinstance(d.kind, Vector):
            part = ["vector", d.kind.element, sorted(identity("element", canonical(x)) for x in v)]
        else:
            part = ["scalar", d.kind, canonical(v)]
        parts.append(identity("parameter", part))
    return dict(instance=instance.id, profile=identity(SCHEMA, sorted(parts)))


def _contacts(rows):
    require(type(rows) is list and 0 < len(rows) <= 10000, "E_SPLIT", "/contacts")
    for row in rows:
        fields(row, "/contacts", ("instance", "profile"))
        require(refs([row["profile"]]), "E_SPLIT", "/contacts")
    ids = [row["instance"] for row in rows]
    require(refs(ids), "E_SPLIT", "/contacts")
    return ids, [row["profile"] for row in rows]


class ScreenedComparison(MeteredComparison):
    def __init__(self, name, task, arms, policy, calls, history, *, training=FRESH):
        self.history = history
        self.training = FRESH
        if training is not FRESH:
            MODULE.encode(training, "/training")
            require(type(training) is list and 0 < len(training) <= 10000, "E_SPLIT", "/training")
            self.training = deepcopy(training)
        super().__init__(name, task, arms, policy, calls)

    def _plan(self):
        plan = super()._plan()
        require(refs([self.history]), "E_EVIDENCE", "/history")
        plan["evaluator"]["contacts.py"] = sha256(Path(__file__).read_bytes()).hexdigest()
        plan["history"] = self.history
        if self.training is not FRESH:
            training = [signature(self.task.contract.problem.bind(item)) for item in self.training]
            require(_contacts(training)[0] == self.policy["seen"], "E_SPLIT", "/training")
            plan["training"] = training
        return plan

    def assign(self, panel, *, expected):
        require(expected == self.pin == identity(PLAN, self._plan()), "E_EVIDENCE", "/plan")
        return ScreenedPanel(self, panel)


class ScreenedPanel(MeteredPanel):
    def __init__(self, comparison, panel):
        ids, profiles = _contacts(panel)
        super().__init__(comparison, ids)
        self.profiles = tuple(profiles)
        self.scope = identity(SCHEMA, [comparison.pin, ids, profiles])

    def freeze(self, saved=FRESH):
        plan = self.comparison
        require(identity(PLAN, plan._plan()) == plan.pin == identity(PLAN, plan.plan)
                and self.scope == identity(SCHEMA, [plan.pin, self.panel, self.profiles]), "E_SCOPE", "/plan")
        frozen = dict(schema=SCHEMA, plan=deepcopy(plan.plan), registration=plan.pin, panel=list(self.panel),
                      profiles=list(self.profiles), declared_overlap=self.overlap,
                      selected=[a[0] for a in plan.arms], outcome="frozen", id=self.scope)
        require(saved is FRESH or identity(SCHEMA, saved) == identity(SCHEMA, frozen), "E_EVIDENCE", "/panel")
        return frozen, plan.arms

    def inputs(self, raw):
        instances = super().inputs(raw)
        require(tuple(signature(x)["profile"] for x in instances) == self.profiles,
                "E_SPLIT", "/profiles")
        return instances


def _extend(frozen, previous, known, protected, missing):
    plan = frozen["plan"]
    policy = plan["policy"]
    ids, shapes = frozen["panel"], frozen["profiles"]
    require(plan["history"] == previous and refs(ids) and refs(policy["seen"])
            and type(shapes) is list and all(refs([x]) for x in shapes)
            and policy["population"] in ("public", "held_out") and len(ids) == len(shapes) == policy["size"]
            and frozen["registration"] == identity(PLAN, plan)
            and frozen["id"] == identity(SCHEMA, [frozen["registration"], ids, shapes]),
            "E_EVIDENCE", "/history")
    # A declared id alone cannot rule out a permutation. A public round
    # may carry unresolved training ids, but they block every held-out panel.
    seen = policy["seen"]
    declared = {("id", x) for x in seen}
    if "training" in plan:
        trained, profiles = _contacts(plan["training"])
        require(trained == seen, "E_EVIDENCE", "/training")
        declared.update(("profile", x) for x in profiles)
        known.update(("trained", x) for x in trained)
        missing.difference_update(trained)
    else:
        missing.update(x for x in seen if ("trained", x) not in known)
    require(protected.isdisjoint(declared), "E_SPLIT", "/training")
    known.update(declared)
    keys = {("id", x) for x in ids} | {("profile", x) for x in shapes}
    require(protected.isdisjoint(keys), "E_SPLIT", "/history")
    if policy["population"] == "held_out":
        require(not missing, "E_SPLIT", "/training")
        require(known.isdisjoint(keys) and len(set(shapes)) == len(shapes),
                "E_SPLIT", "/history")
        protected.update(keys)
    known.update(keys)
    return identity(SCHEMA, [previous, frozen])


class ScreenedRound(PairedRound):
    """Bind the whole panel and reserve it in the same transaction, before opening inputs."""

    def __init__(self, file, name, experiment, *, head=None):
        super().__init__(file, name, experiment)
        self.head = head

    def _history(self, db, *, append=None):
        previous, found = GENESIS, False
        known, protected, missing, count = set(), set(), set(), 0
        require(db.execute("SELECT count(*) FROM rounds").fetchone() ==
                db.execute("SELECT count(*) FROM exposures").fetchone(), "E_EVIDENCE", "/history")
        query = """SELECT e.seq,e.head,r.decision,r.scope,r.name FROM exposures e
                   LEFT JOIN rounds r ON r.name=e.name ORDER BY e.seq"""
        for index, (seq, tip, text, scope, name) in enumerate(db.execute(query), 1):
            require(seq == index and type(text) is str, "E_EVIDENCE", "/history")
            frozen = REPORT.parse(text, "/history")
            require(type(frozen) is dict and frozen.get("schema") == SCHEMA
                    and scope == identity(self.PROTOCOL, [name, frozen["id"]])
                    and name == frozen["plan"]["name"], "E_EVIDENCE", "/round")
            count += len(frozen["panel"]) + len(frozen["plan"]["policy"]["seen"])
            require(count <= MAX_SAMPLES, "E_BUDGET", "/history")
            previous = _extend(frozen, previous, known, protected, missing)
            require(previous == tip, "E_EVIDENCE", "/history")
            found |= scope == self.scope
        if append is None:
            require(found and self.head == previous, "E_EVIDENCE", "/reservation")
            return previous
        require(count + len(append["panel"]) + len(append["plan"]["policy"]["seen"]) <= MAX_SAMPLES,
                "E_BUDGET", "/history")
        return _extend(append, previous, known, protected, missing)

    def start(self):
        frozen, _ = self.experiment.freeze()
        data = REPORT.encode(frozen, "/freeze").decode()
        with closing(sqlite3.connect(self.file)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            db.execute("CREATE TABLE IF NOT EXISTS rounds (name TEXT PRIMARY KEY, scope TEXT NOT NULL, "
                       "stage TEXT NOT NULL, decision TEXT, outcome TEXT)")
            db.execute("CREATE TABLE IF NOT EXISTS paired_attempts (scope TEXT, slot INTEGER, "
                       "status TEXT NOT NULL, digest TEXT NOT NULL, PRIMARY KEY(scope, slot))")
            db.execute("CREATE TABLE IF NOT EXISTS exposures (seq INTEGER PRIMARY KEY, "
                       "name TEXT UNIQUE NOT NULL, head TEXT NOT NULL)")
            tip = self._history(db, append=frozen)
            require(not db.execute("SELECT 1 FROM rounds WHERE name=?", (self.name,)).fetchone()
                    and self.name == frozen["plan"]["name"], "E_ROUND", "/round")
            db.execute("INSERT INTO rounds VALUES (?, ?, 'frozen', ?, NULL)", (self.name, self.scope, data))
            db.execute("INSERT INTO exposures(name, head) VALUES (?, ?)", (self.name, tip))
        return dict(self._report(frozen), history=tip)

    def _check(self):
        require(self.file.is_file(), "E_ROUND", "/round")
        with closing(sqlite3.connect(self.file)) as db:
            db.execute("BEGIN")
            self._history(db)

    def evaluate(self, load_inputs, *, expected):
        self._check()
        return super().evaluate(load_inputs, expected=expected)

    def replay(self, *, expected):
        self._check()
        return super().replay(expected=expected)

    def audit(self, *, expected):
        self._check()
        return super().audit(expected=expected)
