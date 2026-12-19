"""Find and replay a checked flow reformulation for a host allocation goal."""
import argparse
import json
from pathlib import Path
import sys

from core.math import Diagnostic, load
from library.allocation.data import snapshot
from library.allocation.discovery import GOALS, compare, discover

EXAMPLES = Path(__file__).resolve().parents[1] / "examples" / "production"


def inspect(args):
    s = snapshot(load(args.task), args.case)
    opening = load(args.opening) if args.opening else None
    if args.opening and type(opening) is not dict:
        raise Diagnostic("E_TYPE", "/opening", "opening rule", type(opening).__name__)
    options = dict(opening=opening, goal=args.goal, restrict=args.restrict, withdraw=args.withdraw,
                   budget=args.budget)
    benchmark = None
    if args.compare:
        archive, benchmark = compare(s, limit=args.limit, **options)
    else:
        saved = load(args.replay) if args.replay else None
        if args.replay and type(saved) is not dict:
            raise Diagnostic("E_TYPE", "/replay", "archive", type(saved).__name__)
        archive = discover(s, saved=saved, **options)
    if args.save:
        with Path(args.save).open("x", encoding="utf8") as stream:
            json.dump(archive, stream, indent=2)
    run = archive["search"]
    if args.full:
        return dict(status=run["status"], archive=archive, measurements=benchmark)
    rows = {}
    for name in archive["certificates"]:
        node = run["nodes"]["apply/"+name]
        flow = run["nodes"]["apply/"+name+".flow"]["evidence"]
        trace = run["nodes"]["apply/"+name+".model"]["evidence"]
        rows[name] = dict(relation=trace["relation"], branches=trace["branches"],
                          lower=flow["lower"], upper=flow["upper"], original_status=flow["original_status"],
                          goal_status=node["status"], kernel=node["evidence"].get("kernel", {}).get("declarations"))
    best = archive["best"]
    evidence = run["nodes"][best]["evidence"] if best else {}
    structure = archive["structure"]
    return dict(status=run["status"], scope=archive["scope"], case=s.name, goal=args.goal, best=best,
                answer={k: v for k, v in evidence.items() if k != "kernel"}, release=archive["release"],
                pending_purchase=s.proposal, checked=rows, spent=run["spent"], frontier=run["frontier"],
                structure={k: structure[k] for k in ("variables", "constraints", "nonzeros", "fee")},
                blocked={m["entry"]: [m["outstanding"], m["blockers"]] for m in archive["matches"]
                         if m["status"] != "proposal_only"}, replayed=bool(args.replay), measurements=benchmark)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--task", default=EXAMPLES / "task.json")
    parser.add_argument("--case", default="repair2")
    parser.add_argument("--opening", help="Host rule with bucket and nonnegative fee")
    parser.add_argument("--goal", choices=GOALS, default="decision")
    parser.add_argument("--restrict", help="Propose excluding a bucket for upper-bound search")
    parser.add_argument("--budget", type=int, default=64)
    parser.add_argument("--withdraw", action="append", default=[])
    parser.add_argument("--save", help="New archive path")
    parser.add_argument("--full", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", help="Check archive without invoking the flow solver")
    mode.add_argument("--compare", action="store_true", help="Measure and cross-check with direct enumeration")
    parser.add_argument("--limit", type=int, default=100000, help="Direct enumeration candidate cap")
    try:
        result = inspect(parser.parse_args())
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", diagnostic=dict(code="E_INPUT", reason=str(exc)))
    print(json.dumps(result, indent=2))
    return int(result["status"] != "proved")


if __name__ == "__main__":
    sys.exit(main())
