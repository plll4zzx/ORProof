"""Differential review of a validated finite expansion, with direct keyed semantics."""
import argparse
from collections import Counter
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


def review(spec, data, result, *, work=1_000_000):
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
    visits = Counter()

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
            visits[path, expr[1], key, bindings] += 1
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
    require(seen == count, "incomplete decisions")
    rows = {g["path"]: g["reached"] for g in result["goals"] if g["rule"] == "index"}
    require(rows.keys() == result["reads"].keys(), "missing read")
    indexed = set()
    for path, row in result["reads"].items():
        key = row["source"], row["map"], row["key"], tuple(map(tuple, row["bindings"]))
        require(key not in indexed and rows[path] == visits.pop(key, 0), "read count")
        indexed.add(key)
    require(not visits, "unreported read")
    return dict(schema=SCHEMA, status="instance_compared", decisions=seen, feasible=feasible,
                reads=len(rows), family="open", translation_proof="open", acceptance="open")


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
