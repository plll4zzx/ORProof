"""Differential review of a validated finite expansion, with direct keyed semantics."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
import operator
from pathlib import Path
import sys

from core.math import identity
from core.problem import declare
from core.wire import MODULE, REPORT

SCHEMA = "orproof.finite-differential.v1"
BINARY = {"+": operator.add, "-": operator.sub, "*": operator.mul, "==": operator.eq,
          "<": operator.lt, "<=": operator.le, "min": min, "max": max,
          "ceil_div": lambda a, b: -(-a // b)}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def number(value):
    return Fraction(*value["rat"]) if isinstance(value, dict) else value


def review(spec, data, result, *, work=1_000_000, optimum=False):
    """Independent interpreter for the source after syntax and type validation.
    Never use the compiler's slots, expansion tree or Cartesian enumeration for
    the expected values. Check every predicate, including on infeasible points.
    """
    axes = {k: sorted(row["keys"], reverse=row["order"] == "descending") for k, row in spec["sets"].items()}
    require(axes == result["sets"], "set order")
    layouts, params, dense = {}, {}, {}
    for k, kind in spec["params"].items():
        if isinstance(kind, list):
            params[k] = {key: number(v) for key, v in data[k]}
            keys = [i for i in axes[kind[1]] if i in params[k]]
            layouts[k] = dict(axis=kind[1], keys=keys, role="parameter")
            dense[k] = [params[k][i] for i in keys]
        else:
            params[k] = dense[k] = number(data[k])
    ranges, count = [], 1
    for k, d in spec["decisions"].items():
        kind = d["type"]
        n = 1
        if isinstance(kind, list):
            keys = axes[kind[1]]
            layouts[k] = dict(axis=kind[1], keys=keys, role="decision")
            n = len(keys)
        lo, hi = d["domain"]
        if n:
            require(hi-lo < 4096 and (lo == hi or n <= 12), "decision budget")
            count *= (hi-lo+1)**n
            require(count <= 4096, "decision budget")
            ranges.extend([range(lo, hi+1)]*n)
    require(identity("layouts", layouts) == identity("layouts", result["layouts"]), "layout")
    compiled = declare(result["problem"]).bind(result["data"])
    require(dict(compiled.parameters) == {k: tuple(v) if isinstance(v, list) else v for k,v in dense.items()},
            "bound values")
    require(compiled.problem.direction == spec["direction"] and count == result["decisions"], "decision scope")
    visits = defaultdict(Counter)

    def evaluate(expr, path, env, bindings=()):
        nonlocal work
        work -= 1
        require(work >= 0, "source evaluation budget")
        if isinstance(expr, str):
            for var, _, key in reversed(bindings):
                if expr == var:
                    return key
            return env[expr]
        if not isinstance(expr, list):
            return number(expr)
        op = expr[0]
        if op in ("forall", "exists", "sum_over", "product_over"):
            _, variable, axis, body = expr
            vals = (evaluate(body, path+"/3", env, bindings+((variable, axis, k),)) for k in axes[axis])
            if op == "forall":
                return all(vals)
            if op == "exists":
                return any(vals)
            if op == "sum_over":
                return sum(vals)
            value = 1
            for v in vals:
                value *= v
            return value
        if op in ("get", "has"):
            key = evaluate(expr[2], path+"/2", env, bindings)
            if op == "has":
                return key in env[expr[1]]
            visits[path, expr[1], bindings][key] += 1
            return env[expr[1]][key]
        a = evaluate(expr[1], path+"/1", env, bindings)
        if op == "and":
            return a and evaluate(expr[2], path+"/2", env, bindings)
        if op == "or":
            return a or evaluate(expr[2], path+"/2", env, bindings)
        return BINARY[op](a, evaluate(expr[2], path+"/2", env, bindings))

    for i, term in enumerate(spec["assumptions"]):
        require(evaluate(term, f"/assumptions/{i}", params) is True, "assumption")
    seen = feasible = 0
    incumbent = None
    for assignment in product(*ranges):
        source = dict(params)
        point = {}
        cursor = iter(assignment)
        for k in spec["decisions"]:
            if k in layouts:
                source[k] = {key: next(cursor) for key in layouts[k]["keys"]}
                point[k] = list(source[k].values())
            else:
                point[k] = source[k] = next(cursor)
        flags = tuple(evaluate(c, f"/constraints/{i}", source) for i, c in enumerate(spec["constraints"]))
        cost = evaluate(spec["objective"], "/objective", source)
        actual = compiled.evaluate(point)
        require(flags == actual.constraints and cost == actual.objective, "predicate or objective")
        seen += 1
        feasible += int(all(flags))
        if optimum and all(flags):
            # The source enumerates in document order. Only the final point
            # uses the canonical order of names, then the declared key order.
            coords = [x for k in sorted(point) for x in
                      (point[k] if k in layouts else [point[k]])]
            rank = (cost if spec["direction"] == "minimize" else -cost, coords)
            if incumbent is None or rank < incumbent[0]:
                incumbent = rank, cost
    require(seen == count, "incomplete decisions")
    rows = {g["path"]: g["reached"] for g in result["goals"] if g["rule"] == "index"}
    require(rows.keys() == result["reads"].keys(), "missing read")
    indexed = Counter()
    reported = {}
    for path, row in result["reads"].items():
        site = row["source"], row["map"], tuple(map(tuple, row["bindings"]))
        counts = visits.get(site, {})
        require((row["key"] is None) == ("observed" in row), "key observation mode")
        require(row["key"] is None or type(row["key"]) is int, "key type")
        require(reported.setdefault(site, row["key"]) == row["key"], "key copies")
        require(rows[path] == sum(counts.values()), "read count")
        if row["key"] is None:
            expected = [[k, n] for k, n in sorted(counts.items())]
            require(spec["schema"] == "orproof.finite.v2" and
                    identity("keys", row.get("observed")) == identity("keys", expected), "dynamic keys")
        else:
            require(not counts or set(counts) == {row["key"]}, "static key")
        indexed[site] += 1
    require(visits.keys() <= indexed.keys(), "unreported read")

    # Each candidate computes two signed differences. Every strict copy of
    # its key expression must reproduce the same source-side visits.
    sites = Counter()
    def walk(expr, path, bindings=(), copies=1):
        if not isinstance(expr, list):
            return
        op = expr[0]
        if op in ("forall", "exists", "sum_over", "product_over"):
            for k in axes[expr[2]]:
                walk(expr[3], path+"/3", bindings+((expr[1], expr[2], k),), copies)
        elif op in ("get", "has"):
            key = expr[2]
            fixed = key if type(key) is int else next(
                (k for variable, _, k in reversed(bindings) if key == variable), None)
            if op == "get":
                site = path, expr[1], bindings
                require(site in reported and reported[site] == fixed, "source key")
                sites[site] += copies
            factor = 1 if fixed is not None else max(1, 2*len(layouts[expr[1]]["keys"]))
            walk(expr[2], path+"/2", bindings, copies*factor)
        else:
            for i, arg in enumerate(expr[1:], 1):
                walk(arg, f"{path}/{i}", bindings, copies)
    for group in ("assumptions", "constraints"):
        for i, expr in enumerate(spec[group]):
            walk(expr, f"/{group}/{i}")
    walk(spec["objective"], "/objective")
    require(sites == indexed, "read origin or multiplicity")
    report = dict(schema=SCHEMA, status="instance_compared", decisions=seen, feasible=feasible,
                  reads=len(rows), family="open", translation_proof="open", acceptance="open")
    if optimum:
        if incumbent is None:
            report["answer"] = dict(status="infeasible")
        else:
            (_, coords), cost = incumbent
            report["answer"] = dict(status="optimal", point=coords,
                                    numerator=cost.numerator, denominator=cost.denominator)
    return report


def main(argv=None):
    from frontends.finite import check
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("data", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--expect", required=True)
    args = parser.parse_args(argv)
    try:
        result = check(args.problem, args.data)
        saved = REPORT.load(args.receipt, "/receipt")
        require(args.expect == result["receipt"] and identity(SCHEMA, result) == identity(SCHEMA, saved),
                "external pin or regenerated receipt")
        texts = [MODULE.read(p, loc) for p, loc in ((args.problem, "/problem"), (args.data, "/data"))]
        require(result["inputs"] == [sha256(t.encode("utf8")).hexdigest() for t in texts], "changed source")
        report = review(MODULE.parse(texts[0], "/problem"), MODULE.parse(texts[1], "/data"), saved)
        print(json.dumps(dict(report, receipt=args.expect)))
        return 0
    except (ValueError, KeyError, TypeError, OSError, ArithmeticError, RecursionError):
        print(json.dumps(dict(status="rejected", acceptance="open")))
        return 1


if __name__ == "__main__":
    sys.exit(main())
