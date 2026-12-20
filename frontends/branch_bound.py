"""Show remaining proof actions, certify a split list, or extend a checked prefix."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic
from formal.branch_bound import certify
from frontends.mps import read_file, record, registered


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("source", type=Path, nargs="?", help="uncompressed integer MPS")
    source.add_argument("--p0033", type=Path, help="registered MIPLIB 3.0 gzip")
    parser.add_argument("--plan", type=Path, help="fixed-map.v1 (default reverse and complement)")
    parser.add_argument("--proposal", type=Path, required=True, help="root row weights and optional point")
    parser.add_argument("--request", type=Path, required=True, help="original bound goal, budget and split list")
    parser.add_argument("--rule", choices=("bound.v1", "ceiling.v2"), default="bound.v1")
    previous = parser.add_mutually_exclusive_group()
    previous.add_argument("--replay", type=Path, help="regenerate the complete tree without a solver")
    previous.add_argument("--resume", type=Path, help="recheck and extend a strict action prefix")
    parser.add_argument("--save", type=Path, help="create a new receipt")
    args = parser.parse_args(argv)
    timing = {}
    try:
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        receipt = certify(raw, record(args.proposal), record(args.request),
                          recipe=read_file(args.plan) if args.plan else None,
                          replay=record(args.replay), resume=record(args.resume), timing=timing, rule=args.rule)
        if args.save:
            with args.save.open("x", encoding="utf8", newline="\n") as f:
                json.dump(receipt, f, separators=(",", ":"))
                f.write("\n")
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (TimeoutExpired, RuntimeError, OSError, ValueError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 2
    tree = receipt["tree"]
    brief = {k: v for k, v in tree.items() if k != "steps"}
    steps = [dict(action=s["action"], original_bound=s["original_bound"], improvement=s["improvement"])
             for s in tree["steps"]]
    print(json.dumps(dict(id=receipt["id"], replayed=bool(args.replay), goal=receipt["request"]["goal"],
                          timing=timing, steps=steps, **brief), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
