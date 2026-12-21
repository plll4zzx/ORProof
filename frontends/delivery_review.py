"""Compare an independently supplied schedule with the exact return of a reviewed task."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.delivery_link import check_delivery, preflight, subject
from core.intent import require
from core.math import Diagnostic, identity
from core.wire import MODULE, REPORT
from frontends.intent_review import sources
from frontends.task import compile_task, execute

SCHEMA = "orproof.delivery-review.v1"


def review(root, task, statements, book, expected, submission, *, saved=None, pin=None, documents=None):
    scope = subject(compile_task(root, task, documents=documents), statements)
    decision = preflight(scope, book, expected, submission)
    if saved is not None or pin is not None:
        require(type(saved) is dict and type(saved.get("run")) is dict and
                saved.get("id") == pin == identity(SCHEMA, {k:v for k,v in saved.items() if k != "id"}),
                "E_EVIDENCE", "/report")
    run = execute(root, task, [], prove=True, cold=True, saved=saved["run"] if saved else None,
                  documents=documents)
    link = check_delivery(scope, submission, run)
    report = dict(schema=SCHEMA, scope=scope, review=decision, submission=submission, run=run,
                  correspondence=link, acceptance="open", release="withheld")
    result = dict(report, id=identity(SCHEMA, report))
    if saved is not None:
        require(identity(SCHEMA, result) == identity(SCHEMA, saved), "E_REPLAY", "/report")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--document", type=Path, required=True)
    parser.add_argument("--caption", required=True)
    parser.add_argument("--book", type=Path)
    parser.add_argument("--expect-book")
    parser.add_argument("--submission", type=Path)
    parser.add_argument("--expect")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--inventory", action="store_true")
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    args = parser.parse_args(argv)
    try:
        require((args.book is None) == (args.expect_book is None) == (args.submission is None) == args.inventory
                and (args.expect is None) == (args.replay is None), "E_SCOPE", "/mode")
        task = MODULE.load(args.task, "/task")
        statements = sources(args.document, args.caption)
        if args.inventory:
            print(json.dumps(subject(compile_task(args.root, task), statements), sort_keys=True))
            return 0
        saved = REPORT.load(args.replay, "/report") if args.replay else None
        result = review(args.root, task, statements, MODULE.load(args.book, "/book"), args.expect_book,
                        MODULE.load(args.submission, "/submission"), saved=saved, pin=args.expect)
        if args.output:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.output.open("xb") as out:
                out.write(payload)
        print(json.dumps({k:result[k] for k in ("id", "review", "correspondence", "acceptance", "release")}))
        return 0
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", code=exc.code, release="withheld")))
        return 1
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, TimeoutExpired, RecursionError):
        print(json.dumps(dict(status="open", release="withheld")))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
