"""Post-freeze panels for deterministic all-path comparisons under one task."""
from collections import Counter
from contextlib import closing
from copy import copy, deepcopy
from hashlib import sha256
from pathlib import Path
import re
import sqlite3

from core.math import Diagnostic, canonical, fields, identity, scalar
from core.program import explore, replay
from core.program.implementation import interpreter
from .queue import FRESH
from .rounds import SingleOpenRound

PLAN = "orproof.paired-plan.v1"
PANEL = "orproof.paired-panel.v1"
RESULT = "orproof.paired-result.v1"


def require(condition, code, path):
    if not condition:
        raise Diagnostic(code, path, "registered paired comparison", "mismatch")


def refs(values):
    return (type(values) is list and all(type(x) is str and re.fullmatch("[0-9a-f]{64}", x)
                                         for x in values) and len(set(values)) == len(values))


class Comparison:
    """Freeze before the evaluator supplies any test identities. Arm zero is the baseline."""

    def __init__(self, name, task, arms, policy):
        self.task, self.arms = task, tuple(arms)
        self.name, self.policy = name, deepcopy(policy)
        self.plan = self._plan()
        self.pin = identity(PLAN, self.plan)

    def _plan(self):
        task, policy = self.task, self.policy
        fields(policy, "/policy", ("size", "limits", "seen", "population"))
        fields(policy["limits"], "/limits", ("paths", "fuel", "limit"))
        require(type(policy["size"]) is int and 0 < policy["size"] <= 10000 and
                all(type(n) is int and n > 0 for n in policy["limits"].values()), "E_BUDGET", "/limits")
        require(policy["population"] in ("public", "held_out") and refs(policy["seen"]), "E_SPLIT", "/seen")
        require(task.contract.scope == "family" and task.contract.actions == "all"
                and not task.computation.oracles, "E_SCOPE", "/task")
        require(type(self.name) is str and self.name.strip() and 2 <= len(self.arms) <= 32,
                "E_SCOPE", "/arms")
        programs = [dict(label=label, source=source, program=p.id, subject=p.bind(task).id)
                    for label, source, p in self.arms]
        require(all(type(a["label"]) is str and re.fullmatch("[A-Za-z][A-Za-z0-9_-]{0,63}", a["label"])
                    for a in programs) and len({a["label"] for a in programs}) == len(programs)
                and refs([a["source"] for a in programs]) and len({a["program"] for a in programs}) == len(programs),
                "E_DUPLICATE", "/arms")
        return dict(schema=PLAN, name=self.name, task=task.id, arms=programs, baseline=programs[0]["label"],
                    policy=deepcopy(policy), interpreter=interpreter()["id"],
                    evaluator={name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                               for name in ("paired.py", "rounds.py")}, seed=None,
                    criterion="all_paths_execution_checked", metric="worst_path_objective",
                    direction=task.contract.problem.direction)

    def assign(self, panel, *, expected):
        require(expected == self.pin == identity(PLAN, self._plan()), "E_EVIDENCE", "/plan")
        return Panel(self, panel)


def trial(program, task, instance, limits):
    result = explore(program, task, instance, **limits)
    leaves = result["executions"]
    for leaf in leaves:
        replay(program, task, instance, leaf, fuel=limits["fuel"], limit=limits["limit"])
    checked = (result["coverage"] == "complete" and leaves and
               all(row["status"] == "execution_checked" for row in leaves))
    status = result["status"]
    if checked and all("objective" in x["exit"] for x in leaves):
        status = "checked"
    elif checked:
        status = "checked_without_objective"
    elif status == "unknown" and result["frontier"]:
        status = "path_limit"
    costs = [scalar("Rat", x["exit"]["objective"], "/objective") for x in leaves] if status == "checked" else []
    adverse = min if task.contract.problem.direction == "maximize" else max
    reasons = Counter(x["diagnostic"]["code"] for x in leaves if "diagnostic" in x)
    reasons.update(x["exit"]["reason"] for x in leaves if "reason" in x.get("exit", {}))
    return dict(status=status, objective=canonical(adverse(costs)) if costs else None,
                paths=len(leaves), pending=len(result["frontier"]),
                reasons=dict(reasons),
                exploration=identity("exploration", result))


def summarize(rows, labels, direction):
    """No imputation. A signed loss is positive exactly for a worse objective."""
    ref = labels[0]
    summary = {}
    for label in labels:
        counts = Counter(row[label]["status"] for row in rows)
        line = dict(total=len(rows), checked=counts["checked"], statuses=dict(counts))
        if label != ref:
            losses = []
            for i, row in enumerate(rows):
                if row[ref]["status"] == row[label]["status"] == "checked":
                    diff = scalar("Rat", row[label]["objective"], "") - scalar("Rat", row[ref]["objective"], "")
                    losses.append((-diff if direction == "maximize" else diff, i))
            worst = max(losses, default=None, key=lambda pair: pair[0])
            line.update(paired=len(losses), unpaired=len(rows)-len(losses),
                        degraded=sum(delta > 0 for delta, _ in losses),
                        worst_observed_loss=canonical(worst[0]) if worst else None,
                        worst_index=worst[1] if worst else None)
        summary[label] = line
    return summary


class Panel:
    """SingleOpenRound adapter. Reconstruct every registered slot, including after a refutation."""

    def __init__(self, comparison, panel):
        policy = comparison.policy
        require(refs(panel) and len(panel) == policy["size"], "E_SPLIT", "/panel")
        self.overlap = len(set(panel).intersection(policy["seen"]))
        require(policy["population"] == "public" or not self.overlap, "E_SPLIT", "/panel")
        self.comparison, self.panel = comparison, tuple(panel)
        self.record = None
        self.scope = identity(PANEL, [comparison.pin, panel])

    def freeze(self, saved=FRESH):
        plan = self.comparison
        require(identity(PLAN, plan._plan()) == plan.pin == identity(PLAN, plan.plan)
                and self.scope == identity(PANEL, [plan.pin, self.panel]), "E_SCOPE", "/plan")
        frozen = dict(schema=PANEL, plan=deepcopy(plan.plan), registration=plan.pin,
                      panel=list(self.panel), declared_overlap=self.overlap,
                      selected=[a[0] for a in plan.arms], outcome="frozen", id=self.scope)
        require(saved is FRESH or identity(PANEL, saved) == identity(PANEL, frozen), "E_EVIDENCE", "/panel")
        return frozen, plan.arms

    def inputs(self, raw):
        require(type(raw) is list and len(raw) == len(self.panel), "E_SPLIT", "/inputs")
        instances = tuple(self.comparison.task.contract.problem.bind(x) for x in raw)
        require(tuple(x.id for x in instances) == self.panel, "E_SPLIT", "/inputs")
        return instances

    def _evaluate(self, frozen, arms, instances):
        plan = self.comparison
        rows = []
        for i, instance in enumerate(instances):
            row = {}
            for j, (label, _, program) in enumerate(arms):
                row[label] = trial(program, plan.task, instance, plan.policy["limits"])
                if self.record is not None:
                    self.record(i*len(arms)+j, row[label])
            rows.append(row)
        summary = summarize(rows, frozen["selected"], plan.task.contract.problem.direction)
        complete = all(x["checked"] == len(self.panel) for x in summary.values())
        return dict(schema=RESULT, freeze=frozen["id"], status="evaluated" if complete else "incomplete",
                    inputs=[{k: canonical(v) for k, v in x.parameters} for x in instances],
                    summary=summary, rows=rows, family="open", implementation_refinement="open")


class PairedRound(SingleOpenRound):
    """Persist one digest per completed attempt. Prefixes are observations, never scores."""

    def start(self):
        with closing(sqlite3.connect(self.file)) as db, db:
            db.execute("CREATE TABLE IF NOT EXISTS paired_attempts (scope TEXT, slot INTEGER, "
                       "status TEXT NOT NULL, digest TEXT NOT NULL, PRIMARY KEY(scope, slot))")
        return super().start()

    def _record(self, slot, cell):
        with closing(sqlite3.connect(self.file)) as db, db:
            db.execute("INSERT INTO paired_attempts VALUES (?, ?, ?, ?)",
                       (self.scope, slot, cell["status"], identity(RESULT, cell)))

    def evaluate(self, load_inputs, *, expected):
        # A separate adapter leaves replay read-only even after an interrupted write.
        panel = copy(self.experiment)
        panel.record = self._record
        writer = SingleOpenRound(self.file, self.name, panel)
        return writer.evaluate(load_inputs, expected=expected)

    def _attempts(self):
        with closing(sqlite3.connect(self.file)) as db:
            return db.execute("SELECT slot, status, digest FROM paired_attempts WHERE scope=? ORDER BY slot",
                              (self.scope,)).fetchall()

    def replay(self, *, expected):
        report = super().replay(expected=expected)
        result = report["evaluation"]
        require(result is not None, "E_ROUND", "/evaluation")
        cells = [row[k] for row in result["rows"] for k in report["freeze"]["selected"]]
        require(self._attempts() == [(i, x["status"], identity(RESULT, x)) for i, x in enumerate(cells)],
                "E_EVIDENCE", "/attempts")
        return report

    def audit(self, *, expected):
        audit = super().audit(expected=expected)
        entries = self._attempts()
        total = len(self.experiment.panel)*len(self.experiment.comparison.arms)
        require(len(entries) <= total and all(slot == i for i, (slot, _, _) in enumerate(entries))
                and (audit["stage"] != "closed" or len(entries) == total)
                and (not entries or audit["stage"] in ("evaluating", "closed")
                     or audit["failed_phase"] == "evaluating"), "E_EVIDENCE", "/attempts")
        return dict(audit, recorded=len(entries), unrecorded=total-len(entries),
                    prefix=identity(RESULT, [self.scope, entries]), replayed=False)
