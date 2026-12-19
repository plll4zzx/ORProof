"""Run or replay a shared allocation budget, or the paired scale study."""
import argparse
import json
from pathlib import Path
import sys

from core.backends.isolated import clock_ns
from core.math import Diagnostic, load
from library.allocation.study import MODES, PLAN, TEMPLATE, study, trial


def inspect(args):
    plan = load(args.plan)
    saved = load(args.replay) if args.replay else None
    if args.replay and type(saved) is not dict:
        raise Diagnostic("E_REPLAY", "/archive", "object", type(saved).__name__)
    if args.study:
        if any(v is not None for v in (args.cancel_ms, args.mode, args.wall_ms, args.reserve_ms, args.memory_bytes,
                                       args.task, args.case, args.reference, args.tolerance)):
            raise Diagnostic("E_STUDY", "/study", "all treatments fixed in plan", "per-run overrides")
        result = study(plan, saved)
    else:
        budget = dict(plan["budget"])
        for key in budget:
            value = getattr(args, key)
            if value is not None:
                budget[key] = value
        policy = dict(plan["quality"])
        if args.reference:
            policy["reference"] = args.reference
        if args.tolerance:
            numerator, denominator = map(int, args.tolerance.split("/"))
            policy["tolerance"] = dict(rat=[numerator, denominator])
        request = dict(data=load(args.task or TEMPLATE), case=args.case or "repair2", mode=args.mode or "cooperative",
                       quality=policy, budget=budget, enumeration_cap=plan["enumeration_cap"])
        cancel = None
        if args.cancel_ms is not None:
            if args.cancel_ms < 0 or args.replay:
                raise Diagnostic("E_TIME", "/cancel_ms", "nonnegative live deadline", args.cancel_ms)
            deadline = clock_ns()+args.cancel_ms*1000000
            cancel = lambda: clock_ns() >= deadline
        result = trial(request, cancelled=cancel, saved=saved)
    if args.save:
        with Path(args.save).open("x", encoding="utf8") as out:
            json.dump(result, out, ensure_ascii=True, separators=(",", ":"))
            out.write("\n")
    return result if args.full else dict(result["summary"], replayed=bool(args.replay), digest=result["digest"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", default=PLAN)
    parser.add_argument("--study", action="store_true")
    parser.add_argument("--task")
    parser.add_argument("--case")
    parser.add_argument("--mode", choices=MODES)
    parser.add_argument("--reference", choices=("absolute", "incumbent", "optimum"))
    parser.add_argument("--tolerance", help="Exact numerator/denominator")
    for flag in ("wall-ms", "reserve-ms", "memory-bytes", "cancel-ms"):
        parser.add_argument("--"+flag, type=int)
    parser.add_argument("--save", help="Create a new archive")
    parser.add_argument("--replay", help="Recompute mathematical results from the recorded events")
    parser.add_argument("--full", action="store_true")
    try:
        result = inspect(parser.parse_args())
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, ValueError, KeyError, TypeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, indent=2))
    return int(result.get("status") == "invalid" or
               result.get("summary", result).get("stop") == "worker_error")


if __name__ == "__main__":
    sys.exit(main())
