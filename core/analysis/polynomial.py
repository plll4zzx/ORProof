"""Exact proposal search for real univariate optimization. No answer is trusted."""
from fractions import Fraction as Q
from math import comb, gcd, isqrt, lcm

from core.analysis.scopes import inspect_scope, need
from core.math import canonical, scalar


def rational(raw):
    x = scalar("Rat", raw, "/polynomial")
    need(max(abs(x.numerator), x.denominator).bit_length() <= 64, "/polynomial",
         "64-bit rational components", "exceeded", "E_BUDGET")
    return x


def evaluate(cs, x):
    total = Q(0)
    for c in reversed(cs):
        total = total * x + c
    return total


def divisors(n):
    # Partial enumeration only affects discovery. The bound checker covers
    # every real point even when the stationary-point search is incomplete.
    for i in range(1, min(4096, isqrt(n)) + 1):
        if n % i == 0:
            yield i
            if i * i != n:
                yield n // i


def roots(cs):
    while cs and cs[0] == 0:
        yield Q(0)
        cs = cs[1:]
    if len(cs) <= 1:
        return
    if len(cs) == 2:
        yield -cs[0] / cs[1]
        return
    multiple = lcm(*(x.denominator for x in cs))
    nums = [int(c * multiple) for c in cs]
    common = gcd(*nums)
    attempts = 0
    for p in divisors(abs(nums[0]) // common):
        for q in divisors(abs(nums[-1]) // common):
            attempts += 1
            if attempts > 4096:
                return
            if gcd(p, q) == 1:
                for z in (Q(p, q), Q(-p, q)):
                    if evaluate(cs, z) == 0:
                        yield z


def expansion(gap, left, right):
    """Weights of (x-left)^j (right-x)^(d-j), or powers on a ray."""
    center = left if left is not None else right
    degree = len(gap) - 1
    shifted = [sum(gap[i] * comb(i, j) * center**(i-j) for i in range(j, degree+1))
               for j in range(degree+1)]
    if left is None:
        return [c * (-1)**j for j, c in enumerate(shifted)]
    if right is None:
        return shifted
    # Homogenize each power with 1 = ((x-left)+(right-x))/(right-left).
    return [sum(shifted[k] * comb(degree-k, j-k) / (right-left)**(degree-k) for k in range(j+1))
            for j in range(degree+1)]


def cover(gap, cuts):
    pieces = []
    todo = list(reversed([(a, b, 0) for a, b in zip(cuts, cuts[1:])]))
    while todo:
        left, right, depth = todo.pop()
        weights = expansion(gap, left, right)
        if min(weights) >= 0:
            pieces.append(dict(interval=canonical([left, right]), weights=canonical(weights)))
        elif depth < 4 and len(pieces) + len(todo) < 31:
            if left is None:
                mid = right - 2**depth
            elif right is None:
                mid = left + 2**depth
            else:
                mid = (left + right) / 2
            todo.extend([(mid, right, depth+1), (left, mid, depth+1)])
        else:
            return None
    return pieces


def propose(scope, candidate=None):
    inspection = inspect_scope(scope, candidate)
    model, data = inspection["model"], inspection["result"]
    need(model["kind"] == "polynomial" and model["claim"] == "global",
         "/model", "global polynomial optimization", "other scope", "E_CAPABILITY")
    degree = data["degree"]
    need(degree <= 8, "/model/coefficients", "degree at most 8", degree, "E_CAPABILITY")
    need(model["convexity"] != "required" or degree <= 2, "/model/convexity",
         "convexity certificate through degree two", degree, "E_CAPABILITY")
    lo, hi = [None if x is None else rational(x) for x in data["interval"]]
    cs = list(map(rational, data["coefficients"]))
    derivative = [i * cs[i] for i in range(1, len(cs))]
    sign = 1 if model["direction"] == "minimize" else -1

    def feasible(x):
        return (lo is None or lo <= x) and (hi is None or x <= hi)

    stationary = {z for z in roots(derivative) if feasible(z)}
    points = {v for v in (lo, hi, Q(0)) if v is not None and feasible(v)} | stationary
    if candidate is not None:
        points.add(rational(candidate["point"]))
        points.update(map(rational, candidate["comparators"]))
    x = min(points, key=lambda z: (sign * evaluate(cs, z), z))
    value = evaluate(cs, x)
    gap = [sign * (cs[0] - value), *(sign * c for c in cs[1:])]
    interior = sorted(z for z in stationary | {x, Q(0)} if feasible(z) and z not in (lo, hi))
    pieces = [] if lo == hi and lo is not None else cover(gap, [lo, *interior, hi])
    return dict(point=canonical(x), value=canonical(value), pieces=pieces)
