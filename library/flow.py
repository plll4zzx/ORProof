"""Integral min-cost transshipment with independently replayable dual or cut evidence.

Positive supply means net outflow. Nonnegative forward costs permit starting
at all lower bounds. Reverse residual arcs can have negative cost.
"""
from dataclasses import astuple, dataclass
from typing import Tuple

from core.math import Diagnostic, fields, identity


@dataclass(frozen=True)
class Arc:
    tail: int
    head: int
    lower: int
    upper: int
    cost: int


@dataclass(frozen=True)
class Network:
    supply: Tuple[int, ...]
    arcs: Tuple[Arc, ...]

    def __post_init__(self):
        n = len(self.supply)
        if not n or not all(type(x) is int for x in self.supply) or sum(self.supply):
            raise Diagnostic("E_BALANCE", "/supply", "balanced integer supplies", self.supply)
        for i, a in enumerate(self.arcs):
            if (not all(type(x) is int for x in astuple(a)) or
                    not (0 <= a.tail < n and 0 <= a.head < n and
                         0 <= a.lower <= a.upper and a.cost >= 0)):
                raise Diagnostic("E_ARC", f"/arcs/{i}", "valid nonnegative integral arc", astuple(a))

    @property
    def id(self):
        return identity("transshipment.v1", [self.supply, [astuple(a) for a in self.arcs]])

    def value(self, flow):
        if type(flow) not in (list, tuple) or len(flow) != len(self.arcs):
            raise Diagnostic("E_SHAPE", "/flow", len(self.arcs), "wrong arc count")
        remaining = list(self.supply)
        cost = 0
        for i, (a, x) in enumerate(zip(self.arcs, flow)):
            if type(x) is not int or not a.lower <= x <= a.upper:
                raise Diagnostic("E_FLOW", f"/flow/{i}", [a.lower, a.upper], x)
            remaining[a.tail] -= x
            remaining[a.head] += x
            cost += x * a.cost
        if any(remaining):
            raise Diagnostic("E_BALANCE", "/flow", "conservation", remaining)
        return cost


def verify(network, proof):
    """Verify bounds, conservation and residual reduced costs, or a violated cut."""
    if type(proof) is not dict or proof.get("network") != network.id:
        raise Diagnostic("E_SCOPE", "/network", network.id, "missing or different network")
    n = len(network.supply)
    if proof.get("kind") == "cut":
        fields(proof, "", ("network", "kind", "cut"))
        cut = proof["cut"]
        if (type(cut) not in (tuple, list) or not all(type(i) is int and 0 <= i < n for i in cut)
                or len(set(cut)) != len(cut)):
            raise Diagnostic("E_CUT", "/cut", "distinct nodes", cut)
        inside = set(cut)
        supply = sum(network.supply[i] for i in inside)
        capacity = sum(a.upper for a in network.arcs if a.tail in inside and a.head not in inside)
        capacity -= sum(a.lower for a in network.arcs if a.tail not in inside and a.head in inside)
        if supply <= capacity:
            raise Diagnostic("E_CUT", "/cut", "strictly insufficient capacity", capacity)
        return dict(status="infeasible", shortage=supply - capacity, cut=sorted(inside))
    fields(proof, "", ("network", "kind", "flow", "potential"))
    if proof["kind"] != "potential":
        raise Diagnostic("E_KIND", "/kind", "potential or cut", proof["kind"])
    value = network.value(proof["flow"])
    p = proof["potential"]
    if type(p) not in (tuple, list) or len(p) != n or not all(type(v) is int for v in p):
        raise Diagnostic("E_SHAPE", "/potential", n, p)
    for i, (a, x) in enumerate(zip(network.arcs, proof["flow"])):
        reduced = a.cost + p[a.tail] - p[a.head]
        if (x < a.upper and reduced < 0) or (x > a.lower and reduced > 0):
            raise Diagnostic("E_REDUCED_COST", f"/arcs/{i}", "nonnegative residual cost", reduced)
    return dict(status="optimal", value=value)


def _shortest(network, flow, starts):
    n = len(network.supply)
    dist = [None] * n
    pred = [None] * n
    for s in starts:
        dist[s] = 0
    edges = []
    for i, (a, x) in enumerate(zip(network.arcs, flow)):
        if x < a.upper:
            edges.append((a.tail, a.head, a.cost, i, 1, a.upper - x))
        if x > a.lower:
            edges.append((a.head, a.tail, -a.cost, i, -1, x - a.lower))
    for _ in range(n):
        changed = False
        for u, v, cost, i, sign, space in edges:
            if dist[u] is not None and (dist[v] is None or dist[u] + cost < dist[v]):
                dist[v] = dist[u] + cost
                pred[v] = (u, i, sign, space)
                changed = True
        if not changed:
            return dist, pred
    raise RuntimeError("negative residual cycle violates shortest-path invariant")


def solve(network):
    """Return a candidate certificate. The caller must independently run verify."""
    flow = [a.lower for a in network.arcs]
    balance = list(network.supply)
    for a in network.arcs:
        balance[a.tail] -= a.lower
        balance[a.head] += a.lower
    while any(balance):
        sources = [i for i, x in enumerate(balance) if x > 0]
        dist, pred = _shortest(network, flow, sources)
        targets = [i for i, x in enumerate(balance) if x < 0 and dist[i] is not None]
        if not targets:
            return dict(network=network.id, kind="cut", cut=[i for i, d in enumerate(dist) if d is not None])
        end = min(targets, key=dist.__getitem__)
        amount = -balance[end]
        start = end
        path = []
        while pred[start] is not None:
            start, index, sign, space = pred[start]
            path.append((index, sign))
            amount = min(amount, space)
        amount = min(amount, balance[start])
        for index, sign in path:
            flow[index] += amount * sign
        balance[start] -= amount
        balance[end] += amount
    potential, _ = _shortest(network, flow, range(len(balance)))
    return dict(network=network.id, kind="potential", flow=flow, potential=potential)
