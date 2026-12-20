"""Reformulate an integer host and check its original claims with Lean."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic, load, loads
from core.semantics import require
from formal.fixed_map import certify


def run(args):
    saved = load(args.replay) if args.replay else None
    if args.replay:
        require(type(saved) is dict,"/replay","transfer report",saved)
    project = loads(args.project) if args.project is not None else None
    if args.project is not None:
        require(type(project) is dict,"/project","named original decision",project)
    return certify(args.task.read_bytes(),args.plan.read_bytes(),goal=args.goal,
                   candidate=args.candidate.read_bytes() if args.candidate else None,
                   project=project,backend=args.backend,replay=saved)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task",type=Path)
    parser.add_argument("plan",type=Path)
    parser.add_argument("--candidate",type=Path,help="independently supplied target to check")
    parser.add_argument("--project",help="JSON object of original decision values")
    parser.add_argument("--backend",choices=["finite","z3"],default="finite")
    parser.add_argument("--goal",choices=["inspect","optimal","feasible","lower","upper","infeasible"],
                        default="inspect")
    parser.add_argument("--replay",type=Path,help="rebuild the report without invoking an external solver")
    try:
        report = run(parser.parse_args(argv))
    except Diagnostic as exc:
        pending = exc.code in ("E_BACKEND","E_BUDGET")
        print(json.dumps(dict(status="open" if pending else "rejected",diagnostic=exc.record())))
        return 2 if pending else 1
    except (OSError, RuntimeError, TimeoutExpired, ValueError) as exc:
        print(json.dumps(dict(status="open",error=str(exc))))
        return 2
    print(json.dumps(report,sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
