"""Inspect, verify and record an M1 decision against the frozen candidate."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from zipfile import BadZipFile

from .candidate import checkout, inspect_candidate
from . import agent_checks, candidate, interfaces, migration, privacy, rebinding
from .decision import decide, template
from .oracle import read_bundle, verify_tasks
from .probes import run as probe
from .replay import collect, transcript


def evaluate(args):
    commit = (migration.select(args.task_repair,args.client_repair)
              if args.repaired or args.task_repair or args.client_repair else candidate.COMMIT)
    with checkout(commit) as root:
        source = inspect_candidate(root, args.regression, args.audit_log, args.runner_id,
                                   repaired=args.repaired, task_repair=args.task_repair,
                                   client_repair=args.client_repair)
        bundle = read_bundle()
        tasks = verify_tasks(root, bundle)
        observations = interfaces.check(root, bundle)
        observations["rejections"] = probe(root, bundle)
        observations["agent"] = agent_checks.run(root)
        if commit in migration.REPAIRS:
            observations["task_privacy"] = privacy.run(root)
        observations["legacy"] = interfaces.compatibility(root)
        if args.rerun:
            collect(root, args.rerun)
        if args.rerun or args.task_runs:
            fresh, digest = transcript(args.rerun or Path(args.task_runs[0]), commit)
            if args.task_runs and digest != args.task_runs[1]:
                raise ValueError("wrong task transcript or candidate")
            tasks = rebinding.verify_fresh(root,commit,bundle,fresh,digest)
            source = dict(source, task_runs=digest)
    if args.template:
        return template(source)
    row = decide(source, tasks, args.review, observations=observations)
    if args.op == "inspect":
        row["criteria"] = {k: source[k] for k in ("layers","requirements","packages","safety","deliverables")}
        if "migration" in source:
            row["migration"] = source["migration"]
    if args.op == "release" and row["status"] != "PASSED":
        raise ValueError("M1 not signed off, unresolved items: "+str(len(row["unresolved"])))
    return row


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("op", choices=("inspect","verify","report","release"))
    p.add_argument("milestone", choices=("M1",))
    p.add_argument("--regression", nargs=2, metavar=("REPORT","SHA256"))
    p.add_argument("--audit-log", nargs=2, metavar=("JOURNAL","HEAD"))
    p.add_argument("--runner-id", help="runner identity registered independently before regression")
    p.add_argument("--review", nargs=2, metavar=("LEDGER","INDEPENDENT_SHA256"))
    p.add_argument("--template", action="store_true", help="write an unsigned pending review for this exact scope")
    versions = p.add_mutually_exclusive_group()
    versions.add_argument("--repaired", nargs=2, metavar=("RECEIPT_DIR","COMBINE_DIGEST"),
                          help="inspect the Agent repair (69fb53a)")
    versions.add_argument("--task-repair", nargs=2, metavar=("RECEIPT_DIR","COMBINE_DIGEST"),
                          help="inspect the task CLI repair (495e294)")
    versions.add_argument("--client-repair", nargs=2, metavar=("RECEIPT_DIR","COMBINE_DIGEST"),
                          help="inspect the branch client repair (bcee359)")
    tasks = p.add_mutually_exclusive_group()
    tasks.add_argument("--rerun", type=Path, help="record six fresh CLI runs and replays under a new directory")
    tasks.add_argument("--task-runs", nargs=2, metavar=("DIRECTORY_OR_ARCHIVE","DIGEST"),
                       help="bind CLI replays collected for this exact candidate")
    p.add_argument("--output", type=Path, help="new JSON file, never replace an existing verdict")
    args = p.parse_args(argv)
    if args.template and (args.op != "inspect" or args.review):
        p.error("--template requires inspect without --review")
    if args.op == "release" and not args.output:
        p.error("release requires a new --output file")
    try:
        result = evaluate(args)
        raw = json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False)+"\n"
        if args.output:
            with args.output.open("x", encoding="utf8", newline="\n") as output:
                output.write(raw)
            print(json.dumps({k:v for k,v in result.items()
                              if k in ("schema","status","milestone","counts","tests","safety")}))
        else:
            print(raw, end="")
        return int(args.op in ("verify","release") and result["status"] != "PASSED")
    except (OSError, ValueError, RuntimeError, KeyError, AttributeError, TypeError, IndexError,
            BadZipFile, RecursionError, subprocess.SubprocessError) as exc:
        print(json.dumps(dict(status="INVALIDATED", reason=str(exc)[:300])))
        return 2


if __name__ == "__main__":
    sys.exit(main())
