"""Shared file handling and pinned replay for executable finite-scope certificates."""
import argparse
import json
from pathlib import Path
import subprocess

from core.math import Diagnostic, identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import kernel


def binding(raw, submitted, baseline):
    return dict(task=kernel.digest(raw), candidate=None if submitted is None else kernel.digest(submitted),
                baseline=baseline)


def check_baseline(verify, baseline):
    try:
        status = verify(expect=baseline)["status"]
    except (ValueError, KeyError, TypeError, OSError) as exc:
        raise Diagnostic("E_EVIDENCE", "/baseline", "matching source manifest", "invalid or unavailable") from exc
    require(status == "unchanged", "E_EVIDENCE", "/baseline", "pinned source files", status)


def review(schema, solve, certify, verify, raw, submitted, baseline, *, saved=None, expected=None):
    inputs = binding(raw, submitted, baseline)
    replay = expected is not None
    if replay:
        require(type(saved) is dict and saved.get("schema") == schema and saved.get("binding") == inputs
                and identity(schema, saved) == expected, "E_EVIDENCE", "/report",
                "retained digest, original sources and baseline", "mismatch")
    check_baseline(verify, baseline)
    if replay:
        rows = saved.get("answers")
    else:
        scope = MODULE.parse(raw, "/task")
        candidate = MODULE.parse(submitted, "/candidate") if submitted is not None else None
        require(submitted is None or type(candidate) is dict, "E_TYPE", "/candidate", "object", "invalid")
        rows = solve(scope, candidate)
    proof = certify(raw, submitted, rows)
    check_baseline(verify, baseline)
    result = dict(schema=schema, binding=inputs, answers=rows, proof=proof,
                  origin="submitted" if submitted is not None else "synthesized",
                  acceptance="open", publication="withheld")
    digest = identity(schema, result)
    require(not replay or digest == expected, "E_EVIDENCE", "/report", "identical reconstruction", "mismatch")
    return result, digest


def main(description, review_fn, summarize, argv):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("op", choices=("run", "replay"))
    parser.add_argument("task", type=Path)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--expect", help="digest retained separately at the first run")
    args = parser.parse_args(argv)
    try:
        replay = args.op == "replay"
        require(replay == (args.expect is not None), "E_SCOPE", "/expect",
                "digest only and always on replay", "mismatch")
        require(replay or not args.report.exists(), "E_SCOPE", "/report", "unused output", "exists")
        raw = MODULE.read(args.task, "/task")
        submitted = MODULE.read(args.candidate, "/candidate") if args.candidate else None
        saved = REPORT.load(args.report, "/report") if replay else None
        result, digest = review_fn(raw, submitted, args.baseline, saved=saved, expected=args.expect)
        if not replay:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.report.open("xb") as out:
                out.write(payload)
        print(json.dumps(dict(status="replayed" if replay else "recorded", digest=digest,
                              origin=result["origin"], acceptance="open", **summarize(result))))
        return 0
    except Diagnostic as exc:
        error = exc.record()
    except (ValueError, TypeError, KeyError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        error = dict(code="E_REVIEW", reason=str(exc)[:240])
    print(json.dumps(dict(status="rejected", diagnostic=error, acceptance="open")))
    return 1
