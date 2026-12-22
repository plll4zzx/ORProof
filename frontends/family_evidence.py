"""Attach reviewed stack-family theorems to ordinary task reports and replay every revision."""
import argparse
import json
from pathlib import Path
import subprocess

from checks import freeze
from core.math import Diagnostic, fields, identity
from core.program import run
from core.revision import require
from core.wire import MODULE, REPORT
from formal import family_graph as family, kernel
from frontends import task
from frontends.scope_proof import check_baseline

SCHEMA = "orproof.family-evidence.v1"


def reconstruct(manifest, changes, bundle):
    """Share one snapshot between execution, local proofs and all-input proofs."""
    fields(manifest, "/task", ("schema", "imports", "editable", "units", "transforms"))
    fields(manifest["imports"], "/imports", task.ROLES)
    documents = {k:task.source(freeze.ROOT, k, ref) for k, ref in manifest["imports"].items()}
    task.check_changes(changes)
    current = task.compile_task(None, manifest, documents=documents)
    family.context(bundle[0], current.index())
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT, "build", *family.MODULES, *bundle[0]["modules"]).check_returncode()
    report = task.execute(None, manifest, changes, prove=True, cold=True, documents=documents)
    graphs = []
    for change, entry in zip(changes, report["history"], strict=True):
        execution = run(current.revision.program, current.analysis, current.instance)
        graphs.append(family.graph(bundle, current, execution, entry["prior_exit"], version))
        current = current.revise(change)
    task.match(current.index(), report["compiled"], "/compiled")
    graphs.append(family.graph(bundle, current, report["execution"], report["proof"], version))
    return dict(task=report, revisions=graphs)


def review(raw, edits, baseline, profile, pin, *, saved=None, expected=None):
    binding = dict(task=kernel.digest(raw), changes=None if edits is None else kernel.digest(edits),
                   baseline=baseline, profile=profile, profile_pin=pin)
    replay = expected is not None
    require(replay == (saved is not None) and (not replay or
            (type(saved) is dict and saved.get("binding") == binding and identity(SCHEMA, saved) == expected)),
            "E_EVIDENCE", "/report", "original inputs and independently retained digest", "mismatch")
    check_baseline(freeze.verify, baseline)
    bundle = family.package(profile, pin)
    report = reconstruct(MODULE.parse(raw, "/task"), [] if edits is None else MODULE.parse(edits, "/changes"), bundle)
    check_baseline(freeze.verify, baseline)
    result = dict(schema=SCHEMA, binding=binding, acceptance="open", **report)
    digest = identity(SCHEMA, result)
    require(not replay or digest == expected, "E_EVIDENCE", "/report", "identical cold reconstruction", "mismatch")
    return result, digest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=("run", "replay"))
    parser.add_argument("task", type=Path)
    parser.add_argument("--changes", type=Path)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--profile", required=True, help="reviewed Lean package in library/p7")
    parser.add_argument("--profile-pin", required=True, help="operator-approved digest of executable proof package")
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--expect")
    args = parser.parse_args(argv)
    try:
        replay = args.op == "replay"
        require(replay == (args.expect is not None), "E_SCOPE", "/expect", "digest only on replay", "mismatch")
        require(replay or not args.report.exists(), "E_SCOPE", "/report", "unused output", "exists")
        saved = REPORT.load(args.report, "/report") if replay else None
        raw = MODULE.read(args.task, "/task")
        edits = MODULE.read(args.changes, "/changes") if args.changes else None
        result, digest = review(raw, edits, args.baseline, args.profile, args.profile_pin,
                                saved=saved, expected=args.expect)
        if not replay:
            payload = REPORT.encode(result, "/report", newline=True)
            with args.report.open("xb") as out:
                out.write(payload)
        print(json.dumps(dict(status="replayed" if replay else "recorded", digest=digest,
                              typed_family=[g["status"] for g in result["revisions"]],
                              failed_declarations=[g.get("failed_declarations", []) for g in result["revisions"]],
                              instance=result["task"]["proof"]["status"], acceptance="open")))
        return 0
    except Diagnostic as exc:
        error = exc.record()
    except (ValueError, TypeError, KeyError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        error = dict(code="E_REVIEW", reason=str(exc)[:240])
    print(json.dumps(dict(status="rejected", diagnostic=error, acceptance="open")))
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
