"""Deterministic policies on anonymized, checked leaf feedback. No solver or proof authority."""
from fractions import Fraction

from core.math import canonical, scalar
from core.synthesis.branch_policy import box, location, require

ARMS = ("ordered", "fractional")


def feedback(reply):
    """Drop identifiers, feasible solutions, previous trees and row/column labels."""
    result = reply["result"]
    target = result["target"]
    actions = result["request"]["actions"]
    columns = {v["name"]: i for i, v in enumerate(target["variables"])}
    rows = [(r["coefficients"], r["sense"], r["rhs"])
            for s in target["scenarios"] for r in s["rows"]]
    leaves = []
    for goal in reply["obligations"]:
        path = goal["path"]
        i, side = location(actions, path)
        weights = actions[i][side] if path else result["proposal"]["weights"]
        local = box(target, actions, path)
        allowed = {e["kind"]: e for e in goal["allowed"]}
        cuts = [columns[c["variable"]] for c in allowed.get("split", {}).get("cuts", [])]
        leaves.append(dict(path=path, current=goal["current"], needed=goal["missing"],
                           intervals=[[v["lo"], v["hi"]] for v in local["variables"]],
                           weights=weights, cuts=cuts, price="dual" in allowed.get("weights", {}).get("methods", [])))
    return dict(direction=target["direction"], objective=target["objective"], rows=rows,
                leaves=leaves, attempts=reply["remaining"]["attempts"])


def _unique(equations, n):
    """Rational elimination, returning no point for inconsistent or underdetermined systems."""
    pivots = {}
    for row, rhs in equations:
        line = [Fraction(v) for v in (*row, rhs)]
        for j, p in pivots.items():
            if line[j]:
                line = [a-line[j]*b for a, b in zip(line, p)]
        j = next((i for i in range(n) if line[i]), None)
        if j is None:
            if line[-1]:
                return None
            continue
        pivots[j] = [a/line[j] for a in line]
    if len(pivots) != n:
        return None
    point = [Fraction(0)]*n
    for j, p in reversed(list(pivots.items())):
        point[j] = p[-1]-sum(a*b for a, b in zip(p, point))
    return point


def contact(model, leaf):
    """Try to attain the *unrounded* row certificate on the real relaxation."""
    sign = 1 if model["direction"] == "minimize" else -1
    reduced = [sign*c for c in model["objective"]]
    equations = []
    for (coeffs, sense, rhs), w in zip(model["rows"], leaf["weights"]):
        w = scalar("Rat", w, "/weights")
        if w:
            equations.append((coeffs, rhs))
            price = w if sense == "ge" else -w
            reduced = [c-price*a for c, a in zip(reduced, coeffs)]
    for i, (c, (lo, hi)) in enumerate(zip(reduced, leaf["intervals"])):
        if c or lo == hi:
            row = [0]*len(reduced)
            row[i] = 1
            equations.append((row, lo if c >= 0 else hi))
    x = _unique(equations, len(reduced))
    if x is None or any(not lo <= v <= hi for v, (lo, hi) in zip(x, leaf["intervals"])):
        return None
    for coeffs, sense, rhs in model["rows"]:
        delta = sum(a*v for a, v in zip(coeffs, x))-rhs
        if (delta if sense == "ge" else -delta) < 0:
            return None
    return x


def choose(model, arm, history):
    """Keep the last attempt for a cold check. A repair is proposed at most once per leaf."""
    require(arm in ARMS, "E_POLICY", "/arm", ARMS, arm)
    attempts = model["attempts"]
    if history and history[-1]["choice"]["op"] == "check":
        return None
    if not attempts:
        return None
    candidates = []
    tried = [r["choice"]["edit"] for r in history]
    for leaf in model["leaves"] if attempts > 1 else ():
        path = leaf["path"]
        deficit = abs(leaf["needed"]["value"]-leaf["current"]["value"])
        point = contact(model, leaf)
        why = dict(deficit=deficit, current=leaf["current"], needed=leaf["needed"],
                   contact=canonical(point))
        repair = dict(kind="weights", path=path, method="dual")
        if leaf["price"] and repair not in tried and point is None:
            candidates.append(((deficit, 2, 0), dict(op="apply", edit=repair,
                              reason=dict(why, rule="recover_multipliers"))))
        for j in leaf["cuts"]:
            lo, hi = leaf["intervals"][j]
            cut = (lo+hi)//2
            score = Fraction(0)
            if point is not None and arm == "fractional" and point[j].denominator != 1:
                cut = point[j]//1
                score = min(point[j]-cut, cut+1-point[j])
            edit = dict(kind="split", path=path, method="reuse", column=j, cut=cut)
            if edit not in tried:
                rule = "fractional_distance" if score else "ordered_midpoint"
                candidates.append(((deficit, int(bool(score)), score), dict(op="apply", edit=edit,
                                   reason=dict(why, rule=rule, score=canonical(score)))))
    if candidates:
        return (candidates[0] if arm == "ordered" else max(candidates, key=lambda c: c[0]))[1]
    reason = "met" if not model["leaves"] else "reserve_check" if attempts == 1 else "no_candidate"
    return dict(op="check", reason=dict(rule=reason))


def command(reply, choice):
    """Only the protocol adapter maps column positions back to host names."""
    cmd = dict(op=choice["op"], task=reply["task"], base=reply["head"])
    if "edit" in choice:
        patch = choice["edit"].copy()
        if patch["kind"] == "split":
            patch["variable"] = reply["result"]["target"]["variables"][patch.pop("column")]["name"]
        cmd["patch"] = patch
    return cmd
