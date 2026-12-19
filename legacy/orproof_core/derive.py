"""Derive sufficient cap conditions from a two-machine placement template."""
from fractions import Fraction as F
from functools import lru_cache

from .contracts import fields, rational
from .ir import BOOL, INT, VECTOR, parse, variable
from .model import need
from .projection import project, verify_bound
from .search import Line


def parse_template(obj):
    fields(obj, "order where", "program")
    need(obj["order"] in ("input", "promote"), "E_ORDER: expected input or promote")
    env = {x: variable(x, INT) for x in ("job", "machine", "cap")}
    env["h"] = variable("h", VECTOR)
    guard = parse(obj["where"], env, "program.where", BOOL)
    need(guard.op == "<=" and guard.args[1] == env["cap"], "E_GUARD: expected demand <= cap")

    def linear(expr):
        if expr == env["job"]:
            return 0, 1
        if expr.op == "index" and expr.args == (env["h"], env["machine"]):
            return 1, 0
        if expr.op in ("+", "-"):
            a, b = map(linear, expr.args)
            return tuple(x + y if expr.op == "+" else x - y for x, y in zip(a, b))
        if expr.op == "*":
            a, b = expr.args
            if b.op == "literal":
                a, b = b, a
            if a.op == "literal":
                return tuple(a.value * x for x in linear(b))
        raise ValueError("E_GUARD: unsupported term " + expr.text())

    load, factor = linear(guard.args[0])
    need(load == 1 and factor >= 1, "E_GUARD: expected h[machine] + k * job with integer k >= 1")
    return obj["order"], factor


def premises(case, factor):
    # Normalize by B. z is the smaller of the two demands, q is the current duration.
    rows = {
        "nonnegative_a": {"a": -1},
        "nonnegative_b": {"b": -1},
        "nonnegative_job": {"q": -1},
        "job_bound": {"q": 1, "1": -1},
        "workload": {"a": 1, "b": 1, "q": 1, "1": -2},
        "choose_0": {"z": 1, "a": -1, "q": -factor},
        "choose_1": {"z": 1, "b": -1, "q": -factor},
    }
    if case == "first":
        rows["empty"] = {"a": 1}
    elif case == "small":
        rows["below_threshold"] = {"q": 1, "t": -1}
    elif case == "large":
        # Rename the machine carrying the promoted job to a. Relax strict > to >=.
        rows["anchor"] = {"t": 1, "a": -1}
    else:
        need(case == "input", "E_ORDER: unknown placement case")
    return rows


def find_bound(case, source):
    candidates = []
    for row, weights in project(source, ("a", "b", "q")):
        scale = row.get("z", 0)
        if scale > 0:
            line = Line(case, -F(row.get("1", 0), scale), -F(row.get("t", 0), scale))
            candidates.append((line, {k: v / scale for k, v in weights.items()}))
    # Choose one sufficient affine bound per case. Prefer the end of the domain
    # where the extra premise is strongest. Other valid bounds may cross it.
    endpoint = int(case == "large")
    return min(candidates, key=lambda r: (r[0].at(endpoint), r[0].at(1 - endpoint)))


def bound(case, factor, certificate=None):
    source = premises(case, factor)
    if certificate is None:
        line, weights = find_bound(case, source)
    else:
        fields(certificate, "case premises multipliers conclusion", "case certificate")
        line = Line.parse(certificate["conclusion"])
        need(line.name == case, "E_PROJECTION: wrong case")
        need(type(certificate["multipliers"]) is dict, "E_PROJECTION: expected weights")
        weights = {k: rational(v) for k, v in certificate["multipliers"].items()}
    verify_bound(source, weights, line)
    return (
        line,
        {
            "case": case,
            "premises": source,
            "multipliers": {k: str(v) for k, v in weights.items()},
            "conclusion": {
                "name": case,
                "intercept": str(line.intercept),
                "slope": str(line.slope),
            },
        },
    )


def derive(order, factor, certificate=None):
    need(order in ("input", "promote"), "E_ORDER: unknown order")
    need(type(factor) is int and factor >= 1, "E_GUARD: invalid job factor")
    cases = ("first", "small", "large") if order == "promote" else ("input",)
    if certificate is None:
        results = [bound(case, factor) for case in cases]
    else:
        need(
            type(certificate) is dict
            and type(certificate.get("cases")) is list
            and len(certificate["cases"]) == len(cases)
            and all(type(row) is dict for row in certificate["cases"]),
            "E_PROJECTION: missing or invalid cases",
        )
        results = [bound(case, factor, row) for case, row in zip(cases, certificate["cases"])]
    return (
        tuple(line for line, _ in results),
        {
            "method": "fourier_motzkin",
            "order": order,
            "job_factor": factor,
            "scope": "sufficient_local_enabledness",
            "row_format": "sum(coeff * variable) <= 0, key '1' is constant",
            "assumptions": [
                "two identical machines, nonnegative jobs, each visited once, loads only increase",
                "B = max(max job, ceil(total / 2)), B = 0 implies zero demand",
                "B > 0: a, b, q are loads and current job divided by B; 0 <= t <= 1",
                "z = min(a + k*q, b + k*q); k >= 1 implies actual load respects the cap",
            ]
            + (
                [
                    "first placement sees empty machines",
                    "later q > t implies a previous job > t was promoted, rename its machine to a",
                ]
                if order == "promote"
                else []
            ),
            "cases": [certificate for _, certificate in results],
        },
    )


@lru_cache(maxsize=64)
def policy_lines(factor=1):
    return derive("promote", factor)[0]
