"""Check a fixed-decision input against its typed translation and Lean."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic, identity, load
from core.semantics import require
from formal.semantics import certify
from library.allocation.fixed import crosscheck, project


def run(args):
    if args.require_proved_translation:
        raise Diagnostic("E_TRUST", "/translation", "proved decoder and extraction", "open")
    if args.allocation:
        require(not (args.prior or args.candidate), "/allocation", "fixed projection", "override")
        raw = project(args.allocation)
        checked = crosscheck(args.allocation, raw)
        report = dict(schema="orproof.allocation.fixed.v1", projection=checked, receipt=certify(raw))
        report["id"] = identity("allocation-fixed", report)
    else:
        report = certify(args.task.read_bytes(),
                         prior=args.prior.read_bytes() if args.prior else None,
                         candidate=args.candidate.read_bytes() if args.candidate else None)
    if args.replay:
        require(identity("replay",load(args.replay))==identity("replay", report),
                "/replay", "identical regenerated report", "mismatch")
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("task", type=Path, nargs="?")
    group.add_argument("--allocation", choices=["A","B","C"], nargs="+")
    parser.add_argument("--prior", type=Path, help="reprove a predecessor's minimum bound")
    parser.add_argument("--candidate", type=Path, help="compile this input against the original task")
    parser.add_argument("--replay", type=Path, help="recompute and compare the complete JSON report")
    parser.add_argument("--require-proved-translation", action="store_true")
    try:
        report = run(parser.parse_args(argv))
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (OSError, RuntimeError, TimeoutExpired, ValueError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 2
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
