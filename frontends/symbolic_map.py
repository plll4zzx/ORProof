"""Prove an affine MPS reformulation, an objective bound and (when exact) a recovered solution."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic
from formal.symbolic_map import certify
from frontends.mps import read_file, record, registered


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("source", type=Path, nargs="?", help="uncompressed integer MPS")
    group.add_argument("--p0033", type=Path, help="pinned MIPLIB 3.0 gzip file")
    parser.add_argument("--plan", type=Path, help="fixed-map.v1, default reverses and complements columns")
    parser.add_argument("--candidate", type=Path, help="proposed fixed.v1 target to check")
    parser.add_argument("--proposal", type=Path, help="target point, value and rational row weights")
    parser.add_argument("--goal", choices=["bound", "recover", "optimal"], default="bound")
    parser.add_argument("--replay", type=Path, help="check the saved proposal without calling a solver")
    parser.add_argument("--save", type=Path, help="create a new receipt")
    args = parser.parse_args(argv)
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        report = certify(raw, read_file(args.plan) if args.plan else None,
                         candidate=read_file(args.candidate) if args.candidate else None,
                         proposal=record(args.proposal), replay=record(args.replay), goal=args.goal)
        if args.save:
            with args.save.open("x", encoding="utf8") as f:
                json.dump(report, f, indent=2)
                f.write("\n")
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (TimeoutExpired, RuntimeError, OSError, ValueError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 2
    print(json.dumps(dict(id=report["id"], replayed=bool(args.replay), **report["result"]), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
