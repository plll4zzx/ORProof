"""Finite integer neighborhoods, keyed by their exact center and action domain."""
from dataclasses import dataclass

from core.math import Diagnostic, SEMANTICS, Vector, canonical, fields, identity, scalar

SCHEMA = "orproof.neighborhood.v1"


@dataclass(frozen=True)
class Reversals:
    variable: str
    first: int
    exclude_full: bool

    @classmethod
    def read(cls, problem, raw, path):
        fields(raw, path, ("kind", "variable", "first", "exclude_full"))
        variables = [d.name for d in problem.decisions if isinstance(d.kind, Vector)]
        if raw["kind"] != "reverse_segment" or raw["variable"] not in variables:
            raise Diagnostic("E_NEIGHBORHOOD", path, ["reverse_segment", variables], raw)
        return cls(raw["variable"], scalar("Nat", raw["first"], path + "/first"),
                   scalar("Bool", raw["exclude_full"], path + "/exclude_full"))

    def key(self):
        return ["reverse_segment.v1", self.variable, self.first, self.exclude_full]

    def size(self, n):
        length = max(0, n-self.first)
        return length*(length-1)//2 - int(self.exclude_full and length >= 2)

    def actions(self, n):
        for a in range(self.first, n):
            for b in range(a+1, n):
                if not (self.exclude_full and a == self.first and b == n-1):
                    yield a, b

    def apply(self, center, action):
        v = center[self.variable]
        if (type(action) not in (tuple, list) or len(action) != 2
                or any(type(i) is not int for i in action)
                or not self.first <= action[0] < action[1] < len(v)
                or self.exclude_full and tuple(action) == (self.first, len(v)-1)):
            raise Diagnostic("E_ACTION", "/neighborhood/action", "admissible segment endpoints", action)
        a, b = action
        return {**center, self.variable: v[:a] + v[a:b+1][::-1] + v[b+1:]}


@dataclass(frozen=True)
class HammingOne:
    """All single-coordinate absolute assignments in declaration order."""
    axes: tuple

    @classmethod
    def bind(cls, instance):
        params = dict(instance.parameters)
        axes = []
        for d in instance.problem.decisions:
            vector = isinstance(d.kind, Vector)
            size = d.kind.size if vector else 1
            if isinstance(size, str):
                size = params[size]
            if len(axes) + size > 64:
                raise Diagnostic("E_BUDGET", "/decisions", "at most 64 scalar slots", size)
            axes.extend((d.name, i if vector else None, *d.domain) for i in range(size))
        return cls(tuple(axes))

    def key(self):
        return ["hamming.v1", 1, canonical(self.axes)]

    def pack(self, point):
        return [point[k] if i is None else point[k][i] for k, i, _, _ in self.axes]

    def size(self, n):
        return sum(hi-lo+1 for _, _, lo, hi in self.axes)

    def actions(self, n):
        for slot, (_, _, lo, hi) in enumerate(self.axes):
            for v in range(lo, hi+1):
                yield slot, v

    def apply(self, center, action):
        if (type(action) not in (tuple, list) or len(action) != 2
                or any(type(i) is not int for i in action) or not 0 <= action[0] < len(self.axes)):
            raise Diagnostic("E_ACTION", "/neighborhood/action", "axis and integer value", action)
        k, i, lo, hi = self.axes[action[0]]
        v = action[1]
        if not lo <= v <= hi:
            raise Diagnostic("E_ACTION", "/neighborhood/value", [lo, hi], v)
        if i is None:
            return {**center, k: v}
        xs = list(center[k])
        xs[i] = v
        return {**center, k: xs}


def _center(instance, center, neighborhood):
    value = instance.evaluate(center)
    if not value.feasible:
        raise Diagnostic("E_FEASIBILITY", "/center", "feasible center", center)
    if isinstance(neighborhood, HammingOne):
        if HammingOne.bind(instance) != neighborhood:
            raise Diagnostic("E_NEIGHBORHOOD", "/neighborhood", "instance coordinate layout", "mismatch")
    elif (not isinstance(neighborhood, Reversals) or type(neighborhood.variable) is not str
            or type(neighborhood.first) is not int or neighborhood.first < 0
            or type(neighborhood.exclude_full) is not bool
            or type(center.get(neighborhood.variable)) not in (list, tuple)):
        raise Diagnostic("E_NEIGHBORHOOD", "/neighborhood", "valid vector reversal", "invalid descriptor")
    scope = dict(semantics=SEMANTICS, problem=instance.problem.id, instance=instance.id,
                 direction=instance.problem.direction, center=identity("point", center),
                 neighborhood=neighborhood.key())
    return scope, value.objective


def scan(instance, center, neighborhood, actions=None, *, limit=100000):
    scope, cost = _center(instance, center, neighborhood)
    n = len(neighborhood.axes) if isinstance(neighborhood, HammingOne) else len(center[neighborhood.variable])
    total = neighborhood.size(n)
    if actions is not None and type(actions) is not list:
        raise Diagnostic("E_TYPE", "/actions", "list", type(actions).__name__)
    count = total if actions is None else len(actions)
    if type(limit) is not int or limit < 0 or count > limit:
        raise Diagnostic("E_BUDGET", "/neighborhood", limit, count)
    rows, seen = [], set()
    for move in neighborhood.actions(n) if actions is None else actions:
        point = neighborhood.apply(center, move)
        if tuple(move) in seen:
            raise Diagnostic("E_COVERAGE", "/actions", "distinct actions", move)
        seen.add(tuple(move))
        result = instance.evaluate(point)
        rows.append(dict(action=list(move), feasible=result.feasible, objective=canonical(result.objective),
                         delta=canonical(result.objective - cost)))
    return dict(schema=SCHEMA, scope=scope, objective=canonical(cost), rows=rows, total=total,
                coverage="complete" if actions is None else "sample")


def verify(instance, center, neighborhood, certificate, *, require_complete=True, limit=100000):
    fields(certificate, "/neighborhood", ("schema", "scope", "objective", "rows", "total", "coverage"))
    scope, _ = _center(instance, center, neighborhood)
    if certificate["schema"] != SCHEMA or identity("scope", certificate["scope"]) != identity("scope", scope):
        raise Diagnostic("E_SCOPE", "/neighborhood/scope", scope, certificate["scope"])
    rows = certificate["rows"]
    if type(rows) is not list or any(type(row) is not dict or "action" not in row for row in rows):
        raise Diagnostic("E_TYPE", "/neighborhood/rows", "action list", "invalid")
    full = certificate["coverage"] == "complete"
    if require_complete and not full:
        raise Diagnostic("E_COVERAGE", "/neighborhood", "exhaustive scan", certificate["coverage"])
    actions = None if full else [r["action"] for r in rows]
    rebuilt = scan(instance, center, neighborhood, actions, limit=limit)
    if len(rows) != len(rebuilt["rows"]):
        raise Diagnostic("E_COVERAGE", "/neighborhood/rows", len(rebuilt["rows"]), len(rows))
    if identity(SCHEMA, certificate) != identity(SCHEMA, rebuilt):
        raise Diagnostic("E_EVIDENCE", "/neighborhood", "recomputed actions and original costs", "mismatch")
    sign = 1 if instance.problem.direction == "minimize" else -1
    better = [r for r in rebuilt["rows"] if r["feasible"] and sign*scalar("Rat", r["delta"], "/delta") < 0]
    return dict(scope=scope, coverage=rebuilt["coverage"], checked=len(rows), total=rebuilt["total"],
                status="improving_neighbor" if better else "local_checked" if full else "sample_checked",
                improving=better, local="refuted" if better else "proved" if full else "open")
