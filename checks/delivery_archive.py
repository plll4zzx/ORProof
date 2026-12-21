"""Cold replay of reviewed synthetic schedules with all task and review documents embedded."""
import argparse
import json
from pathlib import Path
import subprocess

from checks.freeze import verify
from core.intent import require
from core.math import fields, identity
from core.wire import MODULE, REPORT
from frontends.delivery_review import review
from frontends.intent_review import ROOT, statements
from frontends.task import ROLES, source

SCHEMA = "orproof.delivery-archive.v1"


def snapshot(root, task, document, caption, book, submission):
    text = MODULE.read(task, "/task")
    manifest = MODULE.parse(text, "/task")
    fields(manifest["imports"], "/imports", ROLES)
    imports = {k:source(root, k, manifest["imports"][k], original=True) for k in ROLES}
    path = document.resolve(strict=True)
    require(path.is_relative_to(ROOT/"docs") and path.suffix == ".md", "E_SCOPE", "/document")
    return dict(task=text, imports=imports, document=MODULE.read(path, "/document"),
                reference=path.relative_to(ROOT).as_posix(), caption=caption,
                book=MODULE.read(book, "/book"), submission=MODULE.read(submission, "/submission"))


def reconstruct(inputs, report, report_id, book_id, baseline):
    fields(inputs, "/inputs", ("task", "imports", "document", "reference", "caption", "book", "submission"))
    require(all(type(v) is str and v for k,v in inputs.items() if k != "imports") and
            all(type(v) is str and v for v in (report_id, book_id, baseline)), "E_TYPE", "/inputs")
    fields(inputs["imports"], "/imports", ROLES)
    require(type(report) is dict and report.get("id") == report_id, "E_EVIDENCE", "/report")
    before = verify(expect=baseline)
    require(before["status"] == "unchanged", "E_VERSION", "/baseline")
    task = MODULE.parse(inputs["task"], "/task")
    book = MODULE.parse(inputs["book"], "/book")
    submission = MODULE.parse(inputs["submission"], "/submission")
    rows = statements(inputs["document"], inputs["reference"], inputs["caption"])
    checked = review(None, task, rows, book, book_id, submission, saved=report, pin=report_id,
                     documents=inputs["imports"])
    after = verify(expect=baseline)
    require(after["status"] == "unchanged" and after["current"] == before["current"], "E_VERSION", "/baseline")
    body = dict(schema=SCHEMA, baseline=baseline, sources=before["current"], inputs=inputs, report=checked,
                status="rechecked", scope="synthetic_common_feasibility", release="withheld", acceptance="open",
                trust=dict(authority="unverified", runtime="trusted_interpreter", family="open",
                           decoding="host_and_lean_json", business_optimality="open"))
    # Compiled references include tuples. Expose exactly the bounded JSON
    # data a separate reader receives, including its list representation.
    payload = REPORT.encode(dict(body, id=identity(SCHEMA, body)), "/archive", newline=True)
    return REPORT.parse(payload.decode("utf8"), "/archive")


def replay(archive, expected, report_id, book_id, baseline):
    require(type(archive) is dict and type(expected) is str and archive.get("baseline") == baseline
            and archive.get("id") == expected == identity(SCHEMA, {k:v for k,v in archive.items() if k != "id"}),
            "E_EVIDENCE", "/archive")
    rebuilt = reconstruct(archive["inputs"], archive["report"], report_id, book_id, baseline)
    require(identity(SCHEMA, rebuilt) == identity(SCHEMA, archive), "E_REPLAY", "/archive")
    return rebuilt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--task", type=Path)
    mode.add_argument("--replay", type=Path)
    for key in ("root", "book", "submission", "document", "report", "output"):
        parser.add_argument("--"+key, type=Path)
    parser.add_argument("--caption")
    parser.add_argument("--expect")
    for key in ("expect-report", "expect-book", "baseline"):
        parser.add_argument("--"+key, required=True)
    args = parser.parse_args(argv)
    try:
        pins = args.expect_report, args.expect_book, args.baseline
        capture = (args.book, args.submission, args.document, args.caption, args.report, args.output)
        if args.replay:
            require(args.expect and args.root is None and all(x is None for x in capture), "E_SCOPE", "/mode")
            result = replay(REPORT.load(args.replay, "/archive"), args.expect, *pins)
        else:
            require(all(capture) and args.expect is None, "E_SCOPE", "/mode")
            inputs = snapshot((args.root or Path.cwd()).resolve(), args.task, args.document,
                              args.caption, args.book, args.submission)
            result = reconstruct(inputs, REPORT.load(args.report, "/report"), *pins)
            payload = REPORT.encode(result, "/archive", newline=True)
            with args.output.open("xb") as out:
                out.write(payload)
        print(json.dumps(dict(id=result["id"], report=result["report"]["id"], status=result["status"],
                              correspondence=result["report"]["correspondence"], acceptance="open",
                              release="withheld")))
        return 0
    except (KeyError, ValueError, TypeError, OSError, RuntimeError, subprocess.SubprocessError):
        print(json.dumps(dict(status="rejected", acceptance="open", release="withheld")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
