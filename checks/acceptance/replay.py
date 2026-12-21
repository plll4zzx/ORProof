"""Run the frozen task CLI in fresh processes. Never load a proof into this process."""
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

TASKS = ("schedule", "pack", "schedule-longest", "pack-swapped", "periods-ab", "periods-bc")
FILES = {task+suffix for task in TASKS for suffix in ("","-index","-run","-replay")} | {"transfer"}


def transcript(directory, commit):
    if directory.is_file():
        from . import migration, oracle, rebinding
        if commit!=migration.TASK_FIX:
            raise ValueError("task repair archive on different candidate")
        rows = oracle.pinned_bundle(directory,rebinding.TASK_ARCHIVE)
    else:
        paths = list(directory.glob("*.json"))
        if {p.stem for p in paths} != FILES or len(paths) != len(FILES):
            raise ValueError("replay requires exactly 25 records")
        rows = {p.stem:json.loads(p.read_bytes()) for p in paths}
    raw = json.dumps(["orproof.m1-task-runs.v1",commit,rows], sort_keys=True,
                     separators=(",",":"), allow_nan=False).encode("ascii")
    return rows, sha256(raw).hexdigest()


def capture(output, *, task_repair=False):
    """Collect a new run against the registered repair, independently of the test suites."""
    from .candidate import checkout
    from .migration import REPAIRED, TASK_FIX
    from .oracle import verify_tasks
    commit = TASK_FIX if task_repair else REPAIRED
    with checkout(commit) as root:
        collect(root, output)
        rows, digest = transcript(output, commit)
        verified = verify_tasks(root, rows)
    return dict(commit=commit, digest=digest, files=len(rows), tasks=len(verified))


def collect(candidate, output):
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=False)

    def invoke(key, *args):
        cmd = [sys.executable, "-I", "-B", "-X", "utf8", "-c",
               "import sys;sys.path.insert(0,'.');from frontends.task import main;sys.exit(main())", *args]
        p = subprocess.run(cmd, cwd=candidate, capture_output=True, timeout=1200)
        (output/(key+".json")).write_bytes(p.stdout)
        if p.returncode:
            raise RuntimeError((key, p.returncode, p.stdout[-200:], p.stderr[-200:]))
        return json.loads(p.stdout)

    for name in TASKS:
        task = "examples/tasks/"+name+".json"
        extra = ["--changes", "examples/tasks/"+name+"-changes.json"] if name in TASKS[:2] else []
        invoke(name+"-index", "compile", task)
        report = str(output/(name+".json"))
        recorded = invoke(name+"-run", "run", task, *extra, "--prove", "--report", report)
        cold = invoke(name+"-replay", "replay", task, "--prove", "--report", report,
                      "--expect", recorded["digest"])
        if cold["digest"] != recorded["digest"] or cold["status"] != "replayed":
            raise RuntimeError(name+" cold replay mismatch")
        print(name, cold["proof"]["status"], cold["digest"], file=sys.stderr, flush=True)
    invoke("transfer", "transfer", "examples/tasks/pack.json", "--target",
           "examples/tasks/pack-swapped.json", "--map", "examples/tasks/columns.json")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the repaired candidate")
    parser.add_argument("--task-repair",action="store_true", help="use the repaired local task CLI")
    args = parser.parse_args()
    print(json.dumps(capture(args.output, task_repair=args.task_repair)))
