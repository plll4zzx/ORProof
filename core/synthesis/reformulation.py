"""Deterministic interval tightening and a reversible integer coordinate change."""
from math import gcd, prod
import json

from core.math import Diagnostic
from core.semantics import require, source_value
from core.transforms import fixed

POLICY = "orproof.reformulation.interval-reflection.v1"


def _size(model):
    return prod(v["hi"]-v["lo"]+1 for v in model["variables"])


def _encode(obj):
    return json.dumps(obj, ensure_ascii=True, separators=(",", ":")).encode("ascii")


def propose(model):
    """Read active rows only. No objective oracle or access to the host solution."""
    variables = model["variables"]
    lower = [v["lo"] for v in variables]
    upper = [v["hi"] for v in variables]
    rows = []
    for scenario in model["scenarios"]:
        for row in scenario["rows"]:
            sign = 1 if row["sense"] == "le" else -1
            rows.append((scenario["name"], row["rule"], [sign*c for c in row["coefficients"]],
                         sign*row["rhs"]))
    changes = []
    examined = 0
    conflict = None
    # Limit propagation, not the validity check. Stopping early only weakens the box.
    for _ in range(len(variables)+1):
        before = len(changes)
        for scenario, rule, coefficients, rhs in rows:
            examined += 1
            terms = [a*(l if a >= 0 else h) for a, l, h in zip(coefficients, lower, upper)]
            slack = rhs-sum(terms)
            if slack < 0:
                conflict = dict(scenario=scenario, rule=rule)
                break
            for i, a in enumerate(coefficients):
                if not a:
                    continue
                residual = slack+terms[i]
                # Python // floors, including for negative right-hand sides.
                if a > 0:
                    new = residual//a
                    if new >= upper[i]:
                        continue
                    upper[i] = new
                else:
                    new = -((-residual)//a)
                    if new <= lower[i]:
                        continue
                    lower[i] = new
                changes.append(dict(scenario=scenario, rule=rule, column=i,
                                    side="hi" if a > 0 else "lo", value=new))
        if conflict or len(changes) == before:
            break

    encode, decode, axes = [], [], []
    scale, offset = 0, model["constant"]
    for i, c in enumerate(model["objective"]):
        # Prefer positive coefficients in the normalized <= rows.
        balance = sum((a[i] > 0)-(a[i] < 0) for _, _, a, _ in rows)
        sign = -1 if balance < 0 else 1
        origin = upper[i] if sign < 0 else lower[i]
        axis = [sign if j == i else 0 for j in range(len(variables))]
        axes.append(dict(name="z"+str(i), lo=0, hi=upper[i]-lower[i]))
        encode.append(dict(coefficients=axis, offset=-sign*origin))
        decode.append(dict(coefficients=axis, offset=origin))
        offset += c*origin
        scale = gcd(scale, c)
    orientation = 1 if model["direction"] == "minimize" else -1
    recipe = dict(schema="orproof.fixed-map.v1", variables=axes, encode=encode, decode=decode,
                  dropped=[], direction=model["direction"], scale=scale or 1, offset=orientation*offset,
                  unit=model["unit"] if scale <= 1 else "scaled_cost")
    return dict(policy=POLICY, recipe=recipe, changes=changes, rows_examined=examined, conflict=conflict)


def solve(model, work, phase):
    """Build the transformed instance, check both maps, and return only the original bound."""
    work["proposals"] += 1
    if phase:
        phase("start")
    candidate = propose(model)
    plan = candidate["recipe"]
    work["propagation_rows"] += candidate["rows_examined"]
    if phase:
        phase("propose")
    if plan["dropped"] or model["direction"] != "minimize":
        raise Diagnostic("E_TRANSFER", "/map", "exact minimization reformulation", plan["dropped"])
    # Empty restrictions have no optimum to recover. Preserve their checks and
    # require the corresponding conclusion before returning to the ratio search.
    result = fixed.check(_encode(model), _encode(plan), goal="inspect", phase=phase)
    target, transfer = result["target"], result["transfer"]
    points = _size(target)
    work["target_points"] += points
    work["roundtrip_points"] += _size(model)
    work["cold_points"] += result["reference"]["points"]
    work["transfer_checks"] += transfer["checks"]
    work["recoveries"] += transfer["links"][0]["checked"]["recovery"]
    best = None
    expected_claim = "infeasible" if result["terminal"] is None else "optimal"
    require(expected_claim in transfer["conclusions"], "/reformulation/transfer",
            expected_claim, transfer["conclusions"])
    if result["terminal"] is not None:
        point = [transfer["point"][v["name"]] for v in model["variables"]]
        failed, cost = source_value(model, point)
        expected = plan["scale"]*result["terminal"]["value"]+plan["offset"]
        require(not failed and cost == expected == transfer["objective"] == transfer["bounds"]["lower"],
                "/reformulation/cost", "feasible decision and exact original lower bound", cost)
        best = dict(point=point, value=cost)
    if phase:
        phase("recheck")
    return dict(candidate=candidate, report=result), best, points


def counters():
    return dict(proposals=0, propagation_rows=0, target_points=0, roundtrip_points=0,
                cold_points=0, transfer_checks=0, recoveries=0)
