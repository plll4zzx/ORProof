"""Per-slot budgets for all-path comparisons, including fork probes and leaf replay."""
from collections import Counter
from hashlib import sha256
from pathlib import Path

from core.math import canonical, identity, scalar
from core.program import runtime
from core.program.cost import UNITS
from .paired import PLAN, RESULT, Comparison, Panel, require, summarize

PROTOCOL = "orproof.paired-calls.v1"
COUNTERS = ("forks", "terminals", "replays", "spent", "unused", "terminal_points", "replay_points")


class MeteredComparison(Comparison):
    def __init__(self, name, task, arms, policy, calls):
        self.calls = calls
        super().__init__(name, task, arms, policy)

    def _plan(self):
        plan = super()._plan()
        require(type(self.calls) is int and self.calls > 0, "E_BUDGET", "/calls")
        slots = self.policy["size"]*len(self.arms)
        plan["evaluator"]["metered.py"] = sha256(Path(__file__).read_bytes()).hexdigest()
        plan["allocation"] = dict(protocol=PROTOCOL, per_slot=self.calls, total=slots*self.calls,
                                  order="depth_first_immediate_replay", redistribution=False)
        return plan

    def assign(self, panel, *, expected):
        require(expected == self.pin == identity(PLAN, self._plan()), "E_EVIDENCE", "/plan")
        return MeteredPanel(self, panel)


def attempt(program, task, instance, limits, calls, *, clock=None):
    """One call per interpreter entry. A terminal trace must be replayed before scoring."""
    remaining = [()]
    usage = dict(forks=0, terminals=0, replays=0, terminal_points=0, replay_points=0)
    totals = Counter(dict.fromkeys(UNITS, 0))
    reasons, statuses = Counter(), Counter()
    unverified = None
    worst = None
    adverse = min if task.contract.problem.direction == "maximize" else max
    digest = identity(PROTOCOL, [program.id, task.id, instance.id, limits, calls])
    fuel, limit = limits["fuel"], limits["limit"]
    spent = 0
    elapsed = False
    while remaining and spent < calls and usage["terminals"] < limits["paths"]:
        prefix = remaining.pop()
        spent += 1
        result = runtime._execution(program, task, instance, None, prefix, True, fuel, limit)
        if type(result) is list:
            require(len(result) > 1, "E_COVERAGE", "/fork")
            usage["forks"] += 1
            digest = identity(PROTOCOL, [digest, "fork", prefix, result])
            remaining.extend(reversed(result))
            if clock is not None and clock.expired():
                elapsed = True
                break
            continue
        usage["terminals"] += 1
        usage["terminal_points"] += result.get("exit", {}).get("checked_points", 0)
        digest = identity(PROTOCOL, [digest, "terminal", prefix, result])
        elapsed = clock is not None and clock.expired()
        if elapsed or spent == calls:
            unverified = result["status"]
            break
        spent += 1
        checked = runtime.replay(program, task, instance, result, fuel=fuel, limit=limit)
        usage["replays"] += 1
        digest = identity(PROTOCOL, [digest, "replay", checked])
        statuses[checked["status"]] += 1
        totals.update(checked["counts"])
        outcome = checked.get("exit", {})
        usage["replay_points"] += outcome.get("checked_points", 0)
        if "diagnostic" in checked:
            reasons[checked["diagnostic"]["code"]] += 1
        if "reason" in outcome:
            reasons[outcome["reason"]] += 1
        if checked["status"] == "execution_checked":
            if "objective" not in outcome:
                statuses["without_objective"] += 1
            else:
                cost = scalar("Rat", outcome["objective"], "/objective")
                worst = cost if worst is None else adverse(worst, cost)
        if clock is not None and clock.expired():
            elapsed = True
            break
    stop = None
    if elapsed:
        stop = "time_limit"
        reasons[stop] += 1
    elif unverified is not None or remaining:
        stop = "call_limit" if spent == calls else "path_limit"
        reasons[stop] += 1
    status = next((s for s in ("counterexample", "execution_error", "blocked", "unknown", "partial_checked")
                   if statuses[s]), None)
    if status is None:
        require(statuses["execution_checked"] == usage["replays"], "E_COVERAGE", "/paths")
        status = stop or ("checked_without_objective" if statuses["without_objective"] else "checked")
    work = dict(**usage, spent=spent, unused=calls-spent, unverified=unverified,
                stop=stop, verified_terminal_counts=dict(totals))
    if clock is not None:
        work["checkpoints_ns"] = clock.samples
    return dict(status=status, objective=canonical(worst) if status == "checked" else None,
                paths=usage["terminals"], pending=len(remaining), reasons=dict(reasons), work=work,
                exploration=identity(PROTOCOL, [digest, remaining, work]))


def reconcile(cells, allocation):
    """Check accounting identities before closing or replaying the round."""
    used = Counter()
    n = allocation["per_slot"]
    require(len(cells)*n == allocation["total"], "E_COVERAGE", "/slots")
    deadline = allocation.get("slot_ns")
    if deadline is not None:
        require(type(deadline) is int and deadline > 0, "E_BUDGET", "/slot_ns")
    for cell in cells:
        work = cell["work"]
        pending = work["unverified"] is not None
        require(all(type(work[k]) is int and work[k] >= 0 for k in COUNTERS)
                and type(cell["paths"]) is int and type(cell["pending"]) is int and cell["pending"] >= 0
                and work["terminal_points"] >= work["replay_points"]
                and (pending or work["terminal_points"] == work["replay_points"])
                and work["forks"] + 1 <= work["terminals"] + cell["pending"]
                and work["terminals"] == cell["paths"] == work["replays"] + int(pending)
                and work["spent"] == work["forks"] + work["terminals"] + work["replays"]
                and work["spent"] + work["unused"] == n, "E_BUDGET", "/calls")
        stopped = pending or cell["pending"] > 0
        reason = ("call_limit" if work["spent"] == n else "path_limit") if stopped else None
        if deadline is not None:
            times = work.get("checkpoints_ns")
            require(type(times) is list and len(times) == work["spent"] > 0
                    and all(type(t) is int and t >= 0 for t in times)
                    and all(a <= b and a < deadline for a,b in zip(times,times[1:])),
                    "E_BUDGET", "/checkpoints")
            expired = times[-1] >= deadline
            if expired:
                reason = "time_limit"
                stopped = True
            require(cell["reasons"].get("time_limit",0) == int(expired), "E_COVERAGE", "/time_limit")
            used["expired"] += int(expired)
            used["observed_ns"] += times[-1]
            used["excess_ns"] += max(0, times[-1]-deadline)
        else:
            require("checkpoints_ns" not in work, "E_SCOPE", "/checkpoints")
        require(work["stop"] == reason and (not pending or reason in ("call_limit","time_limit"))
                and (cell["status"] == "checked") == (cell["objective"] is not None)
                and (not stopped or cell["objective"] is None), "E_COVERAGE", "/score")
        for k in COUNTERS:
            used[k] += work[k]
        used["limited"] += int(stopped)
        used["unreplayed"] += int(pending)
    return dict(allocated=allocation["total"], **used)


class MeteredPanel(Panel):
    def _attempt(self, slot, program, instance):
        plan = self.comparison
        return attempt(program, plan.task, instance, plan.policy["limits"], plan.calls)

    def _evaluate(self, frozen, arms, instances):
        plan = self.comparison
        rows, cells = [], []
        for instance in instances:
            row = {}
            for label, _, program in arms:
                cell = self._attempt(len(cells), program, instance)
                if self.record is not None:
                    self.record(len(cells), cell)
                cells.append(cell)
                row[label] = cell
            rows.append(row)
        work = reconcile(cells, frozen["plan"]["allocation"])
        summary = summarize(rows, frozen["selected"], plan.task.contract.problem.direction)
        complete = all(x["checked"] == len(self.panel) for x in summary.values())
        return dict(schema=RESULT, freeze=frozen["id"], status="evaluated" if complete else "incomplete",
                    inputs=[{k:canonical(v) for k,v in x.parameters} for x in instances],
                    work=work, summary=summary, rows=rows, family="open", implementation_refinement="open")
