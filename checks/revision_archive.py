"""Retain complete local vector revisions and reproduce both proof paths without the input tree."""
import argparse
import json
from pathlib import Path
import subprocess

from checks import cost_review
from checks.cost_review import require
from core.math import fields, identity
from core.wire import MODULE, REPORT
from frontends.task import ROLES, source

SCHEMA = "orproof.revision-archive.v1"


def snapshot(root, task, changes):
    raw = MODULE.read(task, "/task")
    manifest = MODULE.parse(raw, "/task")
    fields(manifest["imports"], "/imports", ROLES)
    files = {role: source(root, role, manifest["imports"][role], original=True) for role in ROLES}
    return dict(task=raw, changes=MODULE.read(changes, "/changes"), imports=files)


def reconstruct(inputs, measurement, pin, baseline):
    fields(inputs, "/inputs", ("task", "changes", "imports"))
    require(type(inputs["task"]) is str and type(inputs["changes"]) is str and
            type(measurement) is dict and type(baseline) is str and type(pin) is str, "archive fields")
    fields(inputs["imports"], "/inputs/imports", ROLES)
    manifest = MODULE.parse(inputs["task"], "/task")
    changes = MODULE.parse(inputs["changes"], "/changes")
    records = {}
    audit = cost_review.review(None, manifest, changes, measurement, pin, baseline,
                               documents=inputs["imports"], records=records)
    # Save one copy of the mathematical objects only after exact cross-mode
    # comparison. The attempted modules and reused sites differ by design.
    revisions = []
    for i in range(len(changes)+1):
        rows = {mode: records[mode][i] for mode in cost_review.MODES}
        shared = {mode: {k:v for k,v in row.items() if k != "work"} for mode,row in rows.items()}
        require(identity(SCHEMA, shared["cold"]) == identity(SCHEMA, shared["incremental"]),
                "different revision evidence")
        revisions.append(dict(**shared["cold"], work={mode: row["work"] for mode,row in rows.items()}))
    body = dict(schema=SCHEMA, baseline=baseline, inputs=inputs, measurement=measurement,
                review=audit, revisions=revisions, status="rechecked", scope="local_integer_vector",
                reproduction=dict(seed=None, selector="deterministic", decisions="first_coordinate_fastest",
                                  enumeration_limit=256, execution_fuel=100000, lake_timeout_seconds=120,
                                  proof_cache="per_mode", inputs="embedded_utf8", records="reconstructed"),
                trust=dict(decoding="host_and_lean_json", runtime="trusted_interpreter",
                           modules="installed_lean_and_local_build", duration="consistency_only",
                           memory=audit.get("memory", "sample_consistency_only"), family="open"),
                publication="withheld", acceptance="open")
    return dict(body, id=identity(SCHEMA, body))


def replay(saved, expect, baseline):
    require(type(saved) is dict and saved.get("baseline") == baseline and type(expect) is str and
            saved.get("id") == expect == identity(SCHEMA, {k:v for k,v in saved.items() if k != "id"}),
            "archive or baseline identity")
    rebuilt = reconstruct(saved["inputs"], saved["measurement"], saved["review"]["report"], baseline)
    require(identity(SCHEMA, rebuilt) == identity(SCHEMA, saved), "reconstructed archive mismatch")
    return rebuilt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--task", type=Path)
    mode.add_argument("--replay", type=Path)
    for key in ("changes", "root", "report", "output"):
        parser.add_argument("--"+key, type=Path)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--expect", required=True, help="External measurement id for capture, archive id for replay")
    args = parser.parse_args(argv)
    try:
        if args.replay:
            require(not any((args.changes, args.root, args.report, args.output)), "replay uses embedded inputs")
            saved = REPORT.load(args.replay, "/archive")
            result = replay(saved, args.expect, args.baseline)
        else:
            require(all((args.changes, args.report, args.output)), "capture needs changes, report and output")
            inputs = snapshot((args.root or Path.cwd()).resolve(), args.task, args.changes)
            result = reconstruct(inputs, REPORT.load(args.report, "/report"), args.expect, args.baseline)
            data = REPORT.encode(result, "/archive", newline=True)
            with args.output.open("xb") as out:
                out.write(data)
        print(json.dumps(dict(id=result["id"], report=result["review"]["report"],
                              verdicts=[row["proof"]["status"] for row in result["revisions"]],
                              status=result["status"], acceptance="open", publication="withheld")))
        return 0
    except (ImportError, KeyError, TypeError, ValueError, OSError, RuntimeError, subprocess.SubprocessError):
        print(json.dumps(dict(status="rejected", acceptance="open", publication="withheld")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
