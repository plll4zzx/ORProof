"""Register, run and independently review a paired allocation scale experiment."""
import argparse
import json
from pathlib import Path

from core.math import Diagnostic
from core.wire import FRAME, REPORT
from library.allocation import registration


class Parser(argparse.ArgumentParser):
    def error(self, message):
        raise Diagnostic("E_ARGUMENT", "/arguments", "valid arguments", "invalid")


def execute(args):
    if args.command == "register":
        record = registration.register(FRAME.load(args.plan, "/plan"))
        payload = FRAME.encode(record, "/registration", newline=True)
        with args.output.open("xb") as out:
            out.write(payload)
        return dict(status="registered", id=record["id"], schedule=record["schedule"], trials=record["trials"])
    if args.command == "history":
        options = dict(plan=FRAME.load(args.plan, "/plan"), schedule_id=args.expect)
    else:
        record = FRAME.load(args.registration, "/registration")
        if args.command == "run":
            if args.output.exists():
                raise FileExistsError()
            observations = registration.run(record, args.expect)
            payload = REPORT.encode(observations, "/archive", newline=True)
            with args.output.open("xb") as out:
                out.write(payload)
            summary = observations["summary"]
            return dict(status="observed", registration=args.expect, digest=observations["digest"],
                        trials=summary["trials"], admitted=summary["admitted"], calibrated=summary["calibrated"])
        options = dict(registration=record, pin=args.expect)
    archive = REPORT.load(args.archive, "/archive")
    result = registration.review(archive, args.digest, **options)
    if args.output:
        payload = REPORT.encode(result, "/review", newline=True)
        with args.output.open("xb") as out:
            out.write(payload)
    return result


def main(argv=None):
    parser = Parser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("register", "run", "review", "history"):
        sub = commands.add_parser(name)
        sub.add_argument("--plan" if name in ("register","history") else "--registration", type=Path, required=True)
        sub.add_argument("--output", type=Path, required=name in ("register","run"))
        if name != "register":
            sub.add_argument("--expect", required=True, help="registration id, or historical schedule id for history")
        if name in ("review","history"):
            sub.add_argument("--archive", type=Path, required=True)
            sub.add_argument("--digest", required=True, help="separately retained observation digest")
    try:
        result = execute(parser.parse_args(argv))
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", code=exc.code)))
        return 1
    except (OSError, ValueError, KeyError, AttributeError, IndexError, TypeError, OverflowError):
        print(json.dumps(dict(status="rejected", code="E_INPUT")))
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
