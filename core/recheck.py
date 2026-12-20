"""Pair theorem checks with fresh executions. Timing never enters a proof key."""
from copy import deepcopy
from time import perf_counter_ns

from core.backends import isolated
from core.backends.portfolio import Budget
from core.math import Diagnostic, identity


def _execution(spec, task, revision, limits):
    if not spec["data"]:
        return [], dict(worker_ns=0, peak_worker_bytes=None, interruption=None)
    budget = Budget(limits["wall_ms"], 0, limits["memory_bytes"])
    request = dict(spec=spec, source=revision.source, task=task.id, program=revision.program.id,
                   limits={k: limits[k] for k in ("paths", "fuel", "limit")})
    result = isolated.run("core.agent_worker", request, budget)
    state = result["state"]
    cases = state["cases"] if state else []
    if state and (state["task"], state["program"]) != (task.id, revision.program.id):
        raise Diagnostic("E_SCOPE", "/worker", "current task and program", state["task"])
    return cases, dict(worker_ns=result["elapsed_ns"], peak_worker_bytes=result["peak_worker_bytes"],
                       interruption=result["interruption"])


def _decision(proof, cases, interruption, missing):
    violated = any(c["status"] == "counterexample" for c in cases)
    if violated:
        return "conflict" if proof["status"] == "proved" else "refuted"
    if interruption or missing or any(c["status"] != "instance_checked" for c in cases):
        return "incomplete"
    if proof["status"] == "proved":
        return "proved"
    return "unknown" if proof["status"] == "unknown" else "open"


def _meaning(run):
    # The original certificate on a cache hit belongs to the previous program.
    # Compare the newly bound theorem, obligations and executions instead.
    proof = run["proof"]
    return dict(status=run["status"], cases=run["cases"], pending=run["pending"],
                proof={k: proof.get(k) for k in ("status", "key", "graph", "subject", "goals",
                                                  "reason", "diagnostic", "failed", "scores")},
                axioms=proof.get("receipt", {}).get("backend", {}).get("axioms"))


class Review:
    def __init__(self, spec, prover, *, paths=1000, fuel=100000, limit=100000,
                 wall_ms=30000, memory_bytes=256*1024**2):
        self.spec = deepcopy(spec)
        self.prover = prover
        self.limits = dict(paths=paths, fuel=fuel, limit=limit, wall_ms=wall_ms,
                           memory_bytes=memory_bytes, modules=1)
        self._previous = {}
        self._failures = set()

    def fresh(self):
        prover = deepcopy(self.prover)
        prover.clear()
        return Review(self.spec, prover, **{k: v for k, v in self.limits.items() if k != "modules"})

    def manifest(self):
        return dict(spec=self.spec, limits=self.limits, prover=self.prover.manifest())

    def replay(self, task, revision, report, index, digest):
        if type(index) is not int or not 0 <= index < len(report["cases"]):
            raise Diagnostic("E_INDEX", "/case", "recorded input", index)
        original = report["cases"][index]
        witness = original.get("witness")
        if not witness or witness["digest"] != digest:
            raise Diagnostic("E_EVIDENCE", "/digest", "recorded witness digest", digest)
        limits = report["limits"]
        request = dict(task=task.id, program=revision.program.id, source=revision.source, spec=self.spec,
                       limits=limits, replay=dict(case=index, actions=witness["actions"]))
        result = isolated.run("core.agent_worker", request, Budget(limits["wall_ms"], 0, limits["memory_bytes"]))
        if result["interruption"]:
            return dict(status="unknown", reason=result["interruption"])
        rebuilt = result["state"]
        expected = dict(task=task.id, program=revision.program.id, instance=original["instance"],
                        status=witness["status"], actions=witness["actions"], digest=digest)
        for field, value in expected.items():
            if rebuilt.get(field) != value:
                raise Diagnostic("E_EVIDENCE", "/replay/"+field, value, rebuilt.get(field))
        return dict(status="replayed", scope="single_execution", trace=rebuilt,
                    elapsed_ns=result["elapsed_ns"], peak_worker_bytes=result["peak_worker_bytes"])

    def _run(self, task, revision, rules, limits, cold):
        start = perf_counter_ns()
        cases, costs = _execution(self.spec, task, revision, limits)
        missing = self.spec["data"][len(cases):]
        proof = self.prover.check(revision.program, task, rules, cold=cold, budget=limits["modules"])
        status = _decision(proof, cases, costs["interruption"], missing)
        pending = []
        if proof["status"] != "proved":
            pending.append(dict(kind="proof", reason=proof.get("reason", proof["status"])))
        if costs["interruption"]:
            pending.append(dict(kind="worker", reason=costs["interruption"]))
        pending.extend(dict(kind="unvisited", input=row) for row in missing)
        pending.extend(dict(kind="execution", instance=row["instance"], reason=row["status"])
                       for row in cases if row["status"] not in ("counterexample", "instance_checked"))
        if status == "conflict":
            pending.append(dict(kind="conflict", reason="execution_disagrees_with_theorem"))
        count = len(proof["goals"])
        reused = count if "reused_from" in proof else 0
        costs.update(elapsed_ns=perf_counter_ns()-start, goals=count, reused=reused,
                     kernel_calls=proof["calls"], paths=sum(row["paths"] for row in cases),
                     modules_remaining=limits["modules"]-proof["calls"])
        return dict(status=status, proof=proof, cases=cases, pending=pending, resources=costs)

    def check(self, task, revision, rules, request):
        mode = request.get("mode", "incremental")
        if mode not in ("incremental", "cold", "audit"):
            raise Diagnostic("E_MODE", "/mode", "incremental, cold or audit", mode)
        params = request.get("limits", {})
        if type(params) is not dict:
            raise Diagnostic("E_TYPE", "/limits", "object", type(params).__name__)
        limits = dict(self.limits)
        for k, value in params.items():
            minimum = 1 if k in ("paths", "fuel", "limit") else 0
            if k not in limits or type(value) is not int or not minimum <= value <= limits[k]:
                raise Diagnostic("E_BUDGET", "/limits/"+k, limits.get(k), value)
            limits[k] = value
        run = self._run(task, revision, rules, limits, mode == "cold")
        if mode == "audit":
            cold = self._run(task, revision, rules, limits, True)
            left, right = _meaning(run), _meaning(cold)
            differences = [k for k in left if identity("audit", left[k]) != identity("audit", right[k])]
            uncertain = any(row["status"] in ("unknown", "incomplete") for row in (run, cold))
            run["audit"] = dict(differences=differences, cold=cold,
                                status="inconclusive" if uncertain else "mismatch" if differences else "equal")
            if differences or uncertain:
                run["status"] = "incomplete" if uncertain else "conflict"
                run["pending"].append(dict(kind="audit", reason=run["audit"]["status"]))
                if cold["proof"]["calls"] or cold["status"] == "conflict":
                    self.prover.clear()
        if run["status"] == "conflict":
            self.prover.clear()
        current = {row["name"]: row["id"] for row in run["proof"]["goals"]}
        previous = self._previous
        changes = dict(added=sorted(current.keys()-previous.keys()),
                       removed=sorted(previous.keys()-current.keys()),
                       rebound=sorted(k for k in current.keys() & previous.keys() if current[k] != previous[k]))
        tested = {c["instance"]: c["status"] for c in run["cases"]}
        regression = [dict(instance=i, status=tested.get(i, "unvisited")) for i in sorted(self._failures)]
        self._failures.update(i for i, status in tested.items() if status in ("counterexample", "execution_error"))
        self._previous = current
        return dict(schema="orproof.recheck.v1", revision=revision.id, program=revision.program.id,
                    task=task.id, mode=mode, actions=task.contract.actions, limits=limits,
                    changes=changes, regression=regression, **run)
