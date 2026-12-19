"""Evaluate one point. Neither feasibility nor optimality is inferred from solver status."""
import argparse
import json
import sys

from core.math import Diagnostic, SEMANTICS, canonical, load
from . import bind


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model")
    parser.add_argument("--dialect", required=True)
    parser.add_argument("--data")
    parser.add_argument("--point", required=True, help="JSON file with a decision object")
    args = parser.parse_args()
    try:
        instance = bind(args.model, load(args.data) if args.data else {}, args.dialect)
        result = instance.evaluate(load(args.point))
        report = dict(semantics=SEMANTICS, status="evaluated", dialect=args.dialect,
                      problem=instance.problem.id, instance=instance.id, feasible=result.feasible,
                      constraints=result.constraints, objective=canonical(result.objective),
                      direction=result.direction)
    except Diagnostic as exc:
        report = dict(semantics=SEMANTICS, status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        report = dict(semantics=SEMANTICS, status="invalid",
                      diagnostic=dict(code="E_FILE", path=getattr(exc, "filename", None),
                                      reason=str(exc)))
    print(json.dumps(report, indent=2))
    return int(report["status"] != "evaluated")


if __name__ == "__main__":
    sys.exit(main())
