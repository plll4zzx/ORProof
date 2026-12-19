"""Exact one-parameter upper envelopes of affine branch projections.

Rows represent nonnegative slack. Dropped feasibility rows can weaken a
sufficient condition. No infeasibility or necessity for the host is inferred.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

from core.math import Diagnostic, canonical, fields, identity, scalar
from .linear import Row

SCHEMA = "orproof.parameter-projection.v1"
UNSAVED = object()


def _same(a, b, path, code):
    if identity("projection-field", a) != identity("projection-field", b):
        raise Diagnostic(code, path, "reconstructed evidence", "mismatch")


@dataclass(frozen=True)
class Problem:
    scope: dict
    parameter: str
    value: str
    eliminate: tuple
    branches: dict
    domain: tuple
    target: Fraction

    def __post_init__(self):
        names = (self.parameter, self.value, *self.eliminate)
        if len(set(names)) != len(names) or not self.branches:
            raise Diagnostic("E_SCOPE", "/projection", "distinct axes and nonempty branches", names)
        if len(self.domain) != 2 or not all(type(x) in (int, Fraction) for x in (*self.domain, self.target)):
            raise Diagnostic("E_TYPE", "/projection", "exact domain and target", "invalid")
        if self.domain[0] >= self.domain[1]:
            raise Diagnostic("E_RANGE", "/domain", "positive length", canonical(self.domain))
        for key, rows in self.branches.items():
            if len({r.name for r in rows}) != len(rows):
                raise Diagnostic("E_DUPLICATE", "/branches/"+key, "unique row names", key)
            for r in rows:
                if not r.origin or not all(k in names for k, _ in r.terms):
                    raise Diagnostic("E_ROW", "/branches/"+key, "scoped row with origins", r.record())

    def record(self):
        return dict(scope=self.scope, parameter=self.parameter, value=self.value,
                    eliminate=list(self.eliminate), domain=canonical(self.domain), target=canonical(self.target),
                    branches={k: [r.record() for r in rows] for k, rows in self.branches.items()},
                    direction="sufficient", convention="nonnegative")

    @property
    def id(self):
        return identity(SCHEMA, self.record())


class Budget:
    def __init__(self, limit):
        if type(limit) is not int or limit < 1:
            raise Diagnostic("E_BUDGET", "/projection", "positive work limit", limit)
        self.remaining = limit

    def spend(self, count):
        if count > self.remaining:
            raise Diagnostic("E_BUDGET", "/projection", self.remaining, count)
        self.remaining -= count


@dataclass(frozen=True)
class Line:
    index: int
    slope: Fraction
    intercept: Fraction
    weights: dict

    def __call__(self, x):
        return self.slope*x+self.intercept

    def record(self):
        return dict(index=self.index, slope=canonical(self.slope), intercept=canonical(self.intercept),
                    multipliers={k: canonical(v) for k, v in self.weights.items()})


def _mix(left, right, a, b):
    return {k: a*left.get(k, 0)+b*right.get(k, 0) for k in sorted(left.keys() | right.keys())
            if a*left.get(k, 0)+b*right.get(k, 0)}


def _projection(problem, tag, budget, saved=UNSAVED):
    """Use stable global indices. Replay requires all pairs and no hidden new premises."""
    rows = list(problem.branches[tag])
    budget.spend(len(rows))
    weights = [{r.name: Fraction(1)} for r in rows]
    active = list(range(len(rows)))
    rounds = []
    path = "/projections/"+tag
    if saved is not UNSAVED:
        fields(saved, path, ("rounds", "upper"))
        if type(saved["rounds"]) is not list or len(saved["rounds"]) != len(problem.eliminate):
            raise Diagnostic("E_COVERAGE", path, len(problem.eliminate), "elimination rounds")
    for j, axis in enumerate(problem.eliminate):
        coeff = {i: dict(rows[i].terms).get(axis, 0) for i in active}
        pos = [i for i in active if coeff[i] > 0]
        neg = [i for i in active if coeff[i] < 0]
        carry = [i for i in active if not coeff[i]]
        budget.spend(len(active)+len(pos)*len(neg))
        next_ids = carry.copy()
        steps = []
        for p, n in product(pos, neg):
            a, b = 1/coeff[p], -1/coeff[n]
            u, v = rows[p], rows[n]
            origin = dict(axis=axis, parents=[p, n], multipliers=canonical([a, b]))
            row = Row.make(str(len(rows)), _mix(dict(u.terms), dict(v.terms), a, b),
                           a*u.constant+b*v.constant, origin)
            next_ids.append(len(rows))
            rows.append(row)
            weights.append(_mix(weights[p], weights[n], a, b))
            steps.append(row.record())
        step = dict(axis=axis, carry=carry, combinations=steps)
        if saved is not UNSAVED:
            _same(step, saved["rounds"][j], f"{path}/rounds/{j}", "E_COMBINATION")
        rounds.append(step)
        active = next_ids
    lines = []
    for i in active:
        terms = dict(rows[i].terms)
        divisor = -terms.get(problem.value, 0)
        if divisor > 0:
            lines.append(Line(i, terms.get(problem.parameter, Fraction(0))/divisor,
                              rows[i].constant/divisor, {k: v/divisor for k, v in weights[i].items()}))
    if not lines:
        raise Diagnostic("E_OPEN", path, "a certified affine upper bound", "none")
    upper = [line.record() for line in lines]
    if saved is not UNSAVED:
        _same(upper, saved["upper"], path+"/upper", "E_BOUND")
    return lines, dict(rounds=rounds, upper=upper)


def _choose(lines, x):
    return {k: min(group, key=lambda f: f(x)) for k, group in lines.items()}


def _partition(lines, domain, budget):
    """Proposal only. Replay validates coverage and endpoint order without intersection search."""
    all_lines = [v for group in lines.values() for v in group]
    n = len(all_lines)
    budget.spend(n*(n-1)//2)
    lo, hi = map(Fraction, domain)
    cuts = {lo, hi}
    for left, right in combinations(all_lines, 2):
        if left.slope != right.slope:
            x = (right.intercept-left.intercept)/(left.slope-right.slope)
            if lo < x < hi:
                cuts.add(x)
    pieces = []
    xs = sorted(cuts)
    budget.spend(n*(len(xs)-1))
    for a, b in zip(xs, xs[1:]):
        mid = (a+b)/2
        active = _choose(lines, mid)
        top = max(active, key=lambda k: active[k](mid))
        pieces.append(dict(interval=canonical([a, b]), active={k: v.index for k, v in active.items()}, top=top))
    return pieces


def _check_partition(problem, lines, pieces, budget):
    if type(pieces) is not list or not pieces:
        raise Diagnostic("E_COVERAGE", "/pieces", "partition of parameter domain", "missing")
    budget.spend(len(pieces)*sum(len(group) for group in lines.values()))
    by_id = {k: {line.index: line for line in group} for k, group in lines.items()}
    start, end = problem.domain
    best, feasible = None, []
    for j, piece in enumerate(pieces):
        path = f"/pieces/{j}"
        fields(piece, path, ("interval", "active", "top"))
        fields(piece["active"], path+"/active", lines)
        pair = piece["interval"]
        if type(pair) is not list or len(pair) != 2:
            raise Diagnostic("E_INTERVAL", path, "two endpoints", pair)
        a, b = (scalar("Rat", v, path+"/interval") for v in pair)
        if a != start or not a < b <= end:
            raise Diagnostic("E_COVERAGE", path, "adjacent positive intervals within domain", pair)
        start = b
        active = {}
        for k, ref in piece["active"].items():
            if type(ref) is not int or ref not in by_id[k]:
                raise Diagnostic("E_REFERENCE", path+"/active/"+k, "line of this branch", ref)
            active[k] = by_id[k][ref]
        if type(piece["top"]) is not str or piece["top"] not in active:
            raise Diagnostic("E_REFERENCE", path+"/top", "active branch", piece["top"])
        top = active[piece["top"]]
        # Differences are affine. Both endpoints suffice for the entire closed cell.
        for x in (a, b):
            for k, line in active.items():
                if line(x) > top(x) or any(f(x) < line(x) for f in lines[k]):
                    raise Diagnostic("E_BOUND", path, "branch minima and their maximum", k)
            if best is None or (top(x), x) < best:
                best = top(x), x
        if top.slope > 0:
            b = min(b, (problem.target-top.intercept)/top.slope)
        elif top.slope < 0:
            a = max(a, (problem.target-top.intercept)/top.slope)
        elif top.intercept > problem.target:
            continue
        if a <= b:
            if feasible and feasible[-1][1] == a:
                feasible[-1][1] = b
            else:
                feasible.append([a, b])
    if start != end:
        raise Diagnostic("E_COVERAGE", "/pieces", "entire domain", canonical(start))
    value, x = best
    chosen = _choose(lines, x)
    return dict(parameter=canonical(x), minimum=canonical(value), sufficient=canonical(feasible),
                fits=value <= problem.target, direction="sufficient", scope="projected_upper_envelope",
                selected={k: f.record() for k, f in chosen.items()})


def project(problem, *, saved=UNSAVED, limit=100000):
    budget = Budget(limit)
    declaration = problem.record()
    if saved is not UNSAVED:
        fields(saved, "/certificate", ("schema", "problem", "input", "projections", "pieces", "result"))
        if saved["schema"] != SCHEMA or saved["problem"] != problem.id:
            raise Diagnostic("E_SCOPE", "/certificate", problem.id, saved["problem"])
        _same(declaration, saved["input"], "/input", "E_ORIGIN")
        fields(saved["projections"], "/projections", problem.branches)
    lines, proofs = {}, {}
    for k in problem.branches:
        data = UNSAVED if saved is UNSAVED else saved["projections"][k]
        lines[k], proofs[k] = _projection(problem, k, budget, data)
    pieces = _partition(lines, problem.domain, budget) if saved is UNSAVED else saved["pieces"]
    result = _check_partition(problem, lines, pieces, budget)
    if saved is not UNSAVED:
        _same(result, saved["result"], "/result", "E_BOUND")
    return dict(schema=SCHEMA, problem=problem.id, input=declaration, projections=proofs,
                pieces=pieces, result=result)
