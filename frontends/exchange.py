"""Run or replay a pinned serial portfolio on an original typed model."""
import argparse
import json
from pathlib import Path

from core.backends.exchange import bind_input, run
from core.math import Diagnostic, identity
from core.problem import declare
from core.wire import MODULE, REPORT


class Parser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(2, json.dumps(dict(status="invalid", diagnostic=dict(code="E_ARGUMENT")))+"\n")


def main(argv=None):
    parser = Parser(description=__doc__)
    parser.add_argument("problem")
    parser.add_argument("plan")
    parser.add_argument("--data")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--save")
    mode.add_argument("--replay")
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        if (args.expect is None) != (args.replay is None):
            raise Diagnostic("E_SCOPE", "/expect", "external digest on replay only", "mismatch")
        plan = MODULE.load(args.plan, "/plan")
        model = MODULE.load(args.problem, "/problem")
        data = MODULE.load(args.data, "/data") if args.data is not None else {}
        archive = REPORT.load(args.replay, "/report") if args.replay is not None else None
        instance = bind_input(declare(model), data)
        result = run(instance, plan, saved=archive, expect=args.expect)
        payload = REPORT.encode(result, "/report", newline=True)
        digest = identity(result["schema"], result)
        if args.save is not None:
            with Path(args.save).open("xb") as out:
                out.write(payload)
        summary = {k: v for k, v in result.items() if k not in ("events", "timings", "curve")}
        print(json.dumps(dict(summary, digest=digest, replayed=archive is not None), indent=2))
        return 0
    except Diagnostic as exc:
        error = dict(code=exc.code)
    except (OSError, ValueError, TypeError, KeyError, RecursionError, ArithmeticError):
        error = dict(code="E_INPUT")
    print(json.dumps(dict(status="invalid", diagnostic=error)))
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
