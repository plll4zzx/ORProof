"""Non-enumerating affine transfer for the bounded integer MPS profile."""
import json
from math import gcd, lcm

from core import backends
from core.math import Diagnostic, fields, scalar
from core.mps import translate
from core.semantics import lower_witness, reify, require, source_value
from core.transforms.fixed import _apply, _check, _dot, _sign, derive_witness


def default_recipe(t):
    """Reverse axes, complement each interval, swap objective direction, remove content."""
    vs = t["variables"]
    origin = [v["lo"]+v["hi"] for v in vs]
    n = len(vs)

    def axis(i, offset):
        return dict(coefficients=[-1 if j == n-1-i else 0 for j in range(n)], offset=offset)

    plan = dict(schema="orproof.fixed-map.v1", unit="scaled", dropped=[],
                variables=[dict(v, name=f"y{i}") for i, v in enumerate(reversed(vs))],
                encode=[axis(i, a) for i, a in enumerate(reversed(origin))],
                decode=[axis(i, a) for i, a in enumerate(origin)],
                scale=gcd(*t["objective"]) or 1,
                offset=_sign(t)*(_dot(t["objective"], origin)+t["constant"]),
                direction="maximize" if t["direction"] == "minimize" else "minimize")
    return json.dumps(plan, separators=(",", ":")).encode()


def enclosure(src, dest, rows, path):
    for i, (r, v) in enumerate(zip(rows, dest)):
        limits = [(a*x["lo"], a*x["hi"]) for a, x in zip(r["coefficients"], src)]
        lo = r["offset"]+sum(map(min, limits))
        hi = r["offset"]+sum(map(max, limits))
        _check(v["lo"] <= lo <= hi <= v["hi"], "E_DOMAIN", f"/{path}/{i}",
               [v["lo"], v["hi"]], [lo, hi])


def endpoints(raw, recipe=None, candidate=None):
    src = translate(raw)
    t = reify(src)
    if recipe is None:
        recipe = default_recipe(t)
    p, target, trace = derive_witness(src, recipe)
    dst = lower_witness(target if candidate is None else candidate)
    q = reify(dst)
    require(q == json.loads(target), "/target", "exact substitution of retained rules", "mismatch")
    cols = list(zip(*(r["coefficients"] for r in p["encode"])))
    a = [r["offset"] for r in p["encode"]]
    for i, row in enumerate(p["decode"]):
        c = row["coefficients"]
        _check(_dot(c, a)+row["offset"] == 0 and
               all(_dot(c, col) == int(i == j) for j, col in enumerate(cols)),
               "E_RELATION", f"/decode/{i}", "left inverse", row)
    enclosure(t["variables"], q["variables"], p["encode"], "encode")
    if not p["dropped"]:
        enclosure(q["variables"], t["variables"], p["decode"], "decode")
    return src, dst, p, trace, recipe


def propose(dst):
    """Only the point and multipliers cross the proof boundary. Discard solver claims."""
    raw = backends.solve(dst.instance, unit=dst.unit)
    audit = backends.audit(dst.instance, raw, unit=dst.unit)
    count = len(dst.instance.problem.constraints)
    if audit["point"] is None or audit["dual"]["status"] != "checked":
        raise Diagnostic("E_BACKEND", "/proposal", "a feasible point and dual weights", raw["status"])
    return dict(point=[audit["point"][n] for n in dst.order], value=audit["objective"],
                weights=raw["dual"][:count])


def bound(q, weights):
    """Bound the scaled objective minus a nonnegative sum of row slacks on the target box."""
    rows = [r for s in q["scenarios"] for r in s["rows"]]
    require(type(weights) is list and len(weights) == len(rows), "/weights", len(rows), "wrong dimension")
    ws = [scalar("Rat", w, f"/weights/{i}") for i, w in enumerate(weights)]
    require(all(w >= 0 for w in ws), "/weights", "nonnegative multipliers", weights)
    d = lcm(*(w.denominator for w in ws))
    nums = [int(d*w) for w in ws]
    require(all(z.bit_length() <= 4096 for z in [d, *nums]), "/weights", "bounded certificate", "oversize")
    coef = [d*_sign(q)*c for c in q["objective"]]
    constant = d*_sign(q)*q["constant"]
    for r, w in zip(rows, nums):
        a = w if r["sense"] == "ge" else -w
        coef = [c-a*b for c, b in zip(coef, r["coefficients"])]
        constant += a*r["rhs"]
    residual = constant+sum(min(c*v["lo"], c*v["hi"]) for c, v in zip(coef, q["variables"]))
    return dict(denominator=d, weights=nums, residual=residual, normalized=-((-residual)//d))


def side(t, v):
    return dict(kind="lower" if _sign(t) == 1 else "upper", value=_sign(t)*v)


def check(src, dst, p, proposal):
    only_bound = type(proposal) is dict and set(proposal) == {"weights"}
    fields(proposal, "/proposal", ("weights",) if only_bound else ("point", "value", "weights"))
    t, q = reify(src), reify(dst)
    proof = bound(q, proposal["weights"])
    z = proof["normalized"]
    l = p["scale"]*z+p["offset"]
    result = dict(target_bound=side(q, z), original_bound=side(t, l), certificate=proof,
                  status="bound_only", recovered=None)
    if only_bound:
        result.update(withheld=dict(reason="no_point"))
        return result
    y, v = proposal["point"], proposal["value"]
    require(type(y) is list and len(y) == len(dst.order) and all(type(x) is int for x in y)
            and type(v) is int, "/point", "integer point and cost", proposal)
    evaluated = dst.instance.evaluate(dict(zip(dst.order, y)))
    require(evaluated.feasible and evaluated.objective == v, "/target", "feasible at stated cost", proposal)
    require(z <= _sign(q)*v, "/bound", "compatible with target witness", z)
    x = _apply(p["decode"], y)
    failures, cost = source_value(t, x)
    require(_sign(t)*cost == p["scale"]*_sign(q)*v+p["offset"], "/cost", "exact transfer", cost)
    if p["dropped"]:
        result.update(withheld=dict(reason="dropped_rows", violations=failures,
                                    outside=[a["name"] for a, b in zip(t["variables"], x)
                                             if not a["lo"] <= b <= a["hi"]]))
    else:
        actual = src.instance.evaluate(dict(zip(src.order, x)))
        require(actual.feasible and not failures and actual.objective == cost, "/recovered", "original witness", x)
        result.update(status="optimal" if _sign(t)*cost == l else "feasible_and_bound",
                      recovered=dict(point=x, value=cost), absolute_gap=_sign(t)*cost-l)
    return result
