"""Search and replay an immutable fixed-decision host, one violated scenario at a time."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic, identity, load
from core.semantics import require
from formal.separation import prove
from library.allocation.fixed import crosscheck, project


def run(args):
    raw = project(args.allocation) if args.allocation else args.task.read_bytes()
    actions = load(args.actions) if args.actions else []
    require(type(actions) is list, "/actions", "array of actions", actions)
    report = prove(raw, seed=args.seed, budget=args.budget, cap=args.max_cost, actions=actions)
    if args.allocation:
        # The fixture's exhaustive comparison must never feed a proposal.
        projection = crosscheck(args.allocation,raw) if report["status"]!="open" else None
        report = dict(schema="orproof.allocation.separation.v1", trace=report,
                      scenarios=args.allocation, projection=projection, status=report["status"])
        report["id"] = identity("allocation-separation",report)
    if args.replay:
        saved = load(args.replay)
        require(identity("separation.archive",report)==identity("separation.archive",saved),
                "/replay","identical reconstructed report","mismatch")
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("task", nargs="?", type=Path)
    group.add_argument("--allocation", nargs="+", choices=["A","B","C"])
    parser.add_argument("--seed", nargs="+", help="initial scenario names, default first in host")
    parser.add_argument("--budget", type=int, help="number of authorized additions, 0 to inspect")
    parser.add_argument("--max-cost", type=int, help="immutable upper limit for a minimization task")
    parser.add_argument("--actions", type=Path, help="JSON array of proposed actions from trace frontiers")
    parser.add_argument("--replay", type=Path, help="recompute everything from this invocation's inputs")
    try:
        report = run(parser.parse_args(argv))
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (OSError, RuntimeError, TimeoutExpired, ValueError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 2
    print(json.dumps(report, sort_keys=True))
    return 2 if report.get("status")=="open" else 0


if __name__ == "__main__":
    raise SystemExit(main())
