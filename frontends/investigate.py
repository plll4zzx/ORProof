"""Run or independently replay a bounded B01 joint search."""
import argparse
import json
from pathlib import Path
import sys

from core.math import Diagnostic, load
from library.investigation import EX, UNSAVED, host, investigate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--contract", default=EX/"analysis/b01.json")
    parser.add_argument("--analysis", default=EX/"analysis/offline.json")
    parser.add_argument("--patch", default=EX/"synthesis/scan.patch.json")
    parser.add_argument("--no-refine", action="store_true")
    parser.add_argument("--no-retrieve", action="store_true")
    parser.add_argument("--budget", type=int, default=8)
    parser.add_argument("--full", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save", type=Path)
    group.add_argument("--replay", type=Path)
    args = parser.parse_args()
    try:
        task = host(args.contract, args.analysis)
        result = investigate(task, load(args.patch), budget=args.budget,
                             refine=not args.no_refine, retrieve=not args.no_retrieve,
                             saved=load(args.replay) if args.replay else UNSAVED)
        if args.save:
            with args.save.open("x", encoding="utf8") as f:
                json.dump(result, f, ensure_ascii=False, indent=2)
        if not args.full:
            summary = {k: v for k, v in result.items() if k not in ("scope", "events")}
            for event in result["events"]:
                if event["kind"] == "derive":
                    row = event["derivation"]["projection"]["result"]
                    summary.update(parameter=row["parameter"], envelope=row["minimum"])
                if event["kind"] == "kernel":
                    summary.update({k: event["proof"][k] for k in ("program_upper", "class_lower", "tightness")})
            result = summary
    except Diagnostic as exc:
        result = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError, RecursionError) as exc:
        result = dict(status="invalid", detail=str(exc))
    print(json.dumps(result, ensure_ascii=True, indent=2))
    return int(result["status"] != "kernel_tight_checked")


if __name__ == "__main__":
    sys.exit(main())
