"""Run or replay a pinned serial portfolio on an original typed model."""
import argparse
import json
from pathlib import Path

from core.backends.exchange import SCHEMA, run
from core.math import Diagnostic, identity, load
from core.problem import declare


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("plan")
    parser.add_argument("--data")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--save")
    mode.add_argument("--replay")
    parser.add_argument("--expect")
    args = parser.parse_args()
    try:
        if (args.expect is None) != (args.replay is None):
            raise Diagnostic("E_SCOPE", "/expect", "external digest on replay only", args.expect)
        instance = declare(load(args.problem)).bind(load(args.data) if args.data else {})
        plan = load(args.plan)
        archive = load(args.replay) if args.replay is not None else None
        result = run(instance, plan, saved=archive, expect=args.expect)
        digest = identity(SCHEMA, result)
        if args.save is not None:
            with Path(args.save).open("x", encoding="utf8") as out:
                json.dump(result, out, separators=(",", ":"))
                out.write("\n")
        summary = {k: v for k, v in result.items() if k not in ("events", "timings", "curve")}
        print(json.dumps(dict(summary, digest=digest, replayed=archive is not None), indent=2))
        return 0
    except Diagnostic as exc:
        error = exc.record()
    except (OSError, ValueError, TypeError, RecursionError) as exc:
        error = dict(code="E_INPUT", reason=str(exc))
    print(json.dumps(dict(status="invalid", diagnostic=error), default=str))
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
