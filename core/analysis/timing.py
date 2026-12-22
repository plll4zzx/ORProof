"""Counterfactual information timing on the original two-period allocation domain."""
from core.information import feasible_sets
from core.math import fields
from core.revision import require
from core.semantics import read


SCHEMA = "orproof.capacity-policy.v1"


def schedule(binding, point):
    base = binding.base
    flat = binding.adapter.recover(base, dict(zip(binding.fixed.order, point)))
    width = len(base.buckets)
    return [list(flat[i:i+width]) for i in range(0, len(flat), width)]


def capacities(binding):
    return {name: tuple(dict(root.instance.parameters)["capacity"][:2])
            for name, root in binding.roots.items()}


def compare(binding):
    source = read(binding.expected)
    feasible = feasible_sets(source, source["scenarios"])
    signals = capacities(binding)
    profiles = []
    for k in range(3):
        groups = {}
        for name, signal in signals.items():
            key = signal[:k]
            group = groups.setdefault(key, set(feasible[name]))
            group.intersection_update(feasible[name])
        observations = []
        for name, signal in signals.items():
            key = signal[:k]
            choices = groups[key]
            witness = schedule(binding, min(choices)) if choices else None
            observations.append(dict(scenario=name, visible=list(key), count=len(choices), witness=witness))
        profiles.append(dict(stage=k, feasible=all(groups.values()), observations=observations))
    common = profiles[0]["observations"][0]["count"]
    individual = {r["scenario"]: r["count"] for r in profiles[-1]["observations"]}
    require((common, individual) == (binding.summary["feasible"], binding.summary["by_scenario"]),
            "E_EVIDENCE", "/timing", "matching counts in original and projected domains", "mismatch")
    return dict(profiles=profiles, earliest=next((p["stage"] for p in profiles if p["feasible"]), None),
                common=common)


def validate(binding, candidate):
    """A scenario label identifies a row but may never be used to choose a schedule."""
    fields(candidate, "/candidate", ("schema", "binding", "stage", "allocations"))
    require(candidate["schema"] == SCHEMA and candidate["binding"] == binding.id,
            "E_SCOPE", "/candidate/binding", "original allocation and scenario binding", "different")
    stage, rows = candidate["stage"], candidate["allocations"]
    require(type(stage) is int and 0 <= stage <= 2, "E_RANGE", "/candidate/stage", "0, 1 or 2", stage)
    signals = capacities(binding)
    require(type(rows) is list and len(rows) == len(signals), "E_COVERAGE",
            "/candidate/allocations", "every scenario", "incomplete")
    decisions = {}
    for j, ((name, signal), row) in enumerate(zip(signals.items(), rows)):
        loc = f"/candidate/allocations/{j}"
        require(type(row) is list and len(row) == 2 and row[0] == name,
                "E_COVERAGE", loc, "declared scenario order", "mismatch")
        matrix = row[1]
        require(type(matrix) is list and len(matrix) == len(binding.base.orders) and
                all(type(r) is list and len(r) == len(binding.base.buckets) and
                    all(type(x) is int and x >= 0 for x in r) for r in matrix),
                "E_SHAPE", loc, "complete nonnegative integer allocation", "invalid")
        key = signal[:stage]
        require(decisions.setdefault(key, matrix) == matrix,
                "E_FUTURE", loc, "same schedule for the same visible capacities", "changed")
        flat = tuple(x for r in matrix for x in r)
        require(binding.roots[name].evaluate({"x": flat})["feasible"], "E_RECOVERY", loc,
                "original clauses satisfied", "infeasible")
