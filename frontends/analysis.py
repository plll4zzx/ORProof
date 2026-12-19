"""Declare an analysis goal and independently replay finite comparisons."""
import argparse
import json
import subprocess
import sys

from core.analysis import assess_point, class_lower, compare, declare_analysis, replay_class_lower
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare


def inputs(problem, contract, analysis, data):
    model = declare(load(problem))
    raw = load(contract)
    instances = tuple(model.bind(load(p)) for p in data)
    family = type(raw) is dict and raw.get("scope") == "family"
    host = declare_contract(model, raw, () if family else instances)
    return declare_analysis(host, load(analysis)), instances


def inspect(args):
    task, instances = inputs(args.problem, args.contract, args.analysis, args.data)
    report = task.describe()
    report.update(program_upper="open", tightness="open")
    if args.class_lower or args.point or args.replay:
        if not 0 <= args.on < len(instances):
            raise Diagnostic("E_INDEX", "/on", "input index within --data", args.on)
        instance = instances[args.on]
        if args.replay:
            saved = load(args.replay)
            if type(saved) is dict and saved.get("schema") == "orproof.analysis-report.v1":
                # Only the certificate is input. Rebuild the report, including the proof receipt.
                result = saved.get("result")
                saved = result.get("certificate") if type(result) is dict else None
            result = replay_class_lower(task, instance, saved, limit=args.limit)
        elif args.point:
            result = assess_point(task, instance, load(args.point), limit=args.limit)
        else:
            result = class_lower(task, instance, limit=args.limit)
        if result["status"] == "requires_kernel":
            from formal.analysis import verify_floor
            result = verify_floor(task, instance, result["certificate"], limit=args.limit)
        return dict(report, result=result, status=result["status"])
    comparisons = [compare(task, inst, limit=args.limit).report() for inst in instances]
    status = next((s for s in ("blocked", "unknown", "empty") if any(c["status"] == s for c in comparisons)),
                  "instances_checked" if comparisons else "declared")
    return dict(report, comparisons=comparisons, status=status)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("contract")
    parser.add_argument("analysis")
    parser.add_argument("--data", action="append", default=[])
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--class-lower", action="store_true")
    modes.add_argument("--point")
    modes.add_argument("--replay", help="A class-floor certificate or a report containing one.")
    parser.add_argument("--on", type=int, default=0, help="Input index for a witness or a point check")
    parser.add_argument("--limit", type=int, default=100000)
    args = parser.parse_args()
    try:
        result = inspect(args)
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    except (RuntimeError, subprocess.TimeoutExpired) as exc:
        result = dict(status="environment_error", diagnostic=dict(reason=str(exc)))
    print(json.dumps(result, indent=2))
    return int(result["status"] not in ("declared", "instances_checked", "finite_lower_checked",
                                        "kernel_lower_checked", "satisfied"))


if __name__ == "__main__":
    sys.exit(main())
