"""Bind a problem chain, inspect its obligations, or replay a transfer proof."""
import argparse
import json
import sys

from core.math import Diagnostic, canonical, load
from core.problem import declare
from core.transforms import REPORT, bind, verify
from formal.transform import verify as kernel


def inspect(args):
    instance = declare(load(args.problem)).bind(load(args.data) if args.data else {})
    box = load(args.box) if args.box else None
    plan = load(args.plan)
    params = dict(unit=args.unit, box=box, goal=args.goal, limit=args.limit)
    if args.emit == "obligations":
        chain = bind(instance, plan, unit=args.unit, box=box)
        return dict(status="planned", chain=chain.id, endpoints=[p.record() for p in chain.endpoints],
                    target_data=dict(chain.endpoints[-1].instance.parameters), verified=False,
                    **chain.plan(args.goal))
    if args.target is None:
        raise Diagnostic("E_MISSING", "/target", "terminal evidence file", None)
    evidence = load(args.target)
    if args.replay:
        saved = load(args.replay)
        if type(saved) is dict and saved.get("schema") == REPORT:
            saved = saved.get("certificate")
        result = verify(instance, plan, evidence, saved=saved, **params)
    else:
        result = verify(instance, plan, evidence, **params)
    if not args.python_only:
        try:
            proof = kernel(instance, plan, evidence, **params)
        except Diagnostic as exc:
            if exc.code not in ("E_ENCODING", "E_BUDGET"):
                raise
            proof = dict(status="unknown", diagnostic=exc.record())
        result.update(kernel=proof, status=proof["status"])
        if proof["status"] != "kernel_transform_checked":
            return result
    if args.emit == "certificate":
        return result["certificate"]
    if args.emit == "exit":
        if box is not None or args.unit != "cost" or args.goal not in ("optimal", "infeasible"):
            raise Diagnostic("E_SCOPE", "/exit", "original root with optimal or infeasible goal", args.goal)
        if args.goal == "infeasible":
            return dict(kind="infeasible", certificate=result["certificate"])
        return dict(kind="solution", point=result["result"]["point"], certificate=result["certificate"])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("--plan", required=True)
    parser.add_argument("--data")
    parser.add_argument("--box")
    parser.add_argument("--unit", default="cost")
    parser.add_argument("--goal", default="inspect")
    parser.add_argument("--target")
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--replay")
    parser.add_argument("--emit", choices=("report", "certificate", "exit", "obligations"), default="report")
    args = parser.parse_args()
    try:
        result = inspect(args)
    except Diagnostic as exc:
        result = dict(status="unknown" if exc.code == "E_BUDGET" else "invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, ensure_ascii=True, indent=2, default=canonical))
    return int(result.get("status") not in (None, "planned", "instance_checked", "kernel_transform_checked"))


if __name__ == "__main__":
    sys.exit(main())
