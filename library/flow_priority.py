"""Lexicographic transshipment. The host supplies a nonnegative per-unit priority for every arc."""
from dataclasses import replace

from core.math import Diagnostic
from library.flow import Network, solve, verify


def weighted(network, fees):
    if len(fees) != len(network.arcs) or any(type(x) is not int or x < 0 for x in fees):
        raise Diagnostic("E_COST", "/fees", "one natural cost per arc", "invalid")
    # The largest possible change in the secondary objective is bounded
    # by its range over the box, regardless of the conservation equations.
    weight = 1 + sum((e.upper-e.lower)*e.cost for e in network.arcs)
    arcs = tuple(replace(e, cost=e.cost+weight*f) for e, f in zip(network.arcs, fees))
    return Network(network.supply, arcs), weight


def assess(network, fees, *, evidence=None):
    combined, weight = weighted(network, fees)
    if evidence is None:
        evidence = solve(combined)
    result = verify(combined, evidence)
    if result["status"] == "optimal":
        xs = evidence["flow"]
        first = sum(f*x for f, x in zip(fees, xs))
        second = network.value(xs)
        if result["value"] != weight*first+second:
            raise Diagnostic("E_OBJECTIVE_MAP", "/flow", "weighted sum", "mismatch")
        result.update(priority=first, secondary=second)
    return dict(network=network.id, fees=list(fees), weight=weight, evidence=evidence, result=result)
