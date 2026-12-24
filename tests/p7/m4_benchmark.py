"""Pre-register and supervise paired high-dimensional transfer experiments."""
import argparse
import json
import os
from pathlib import Path
import platform
import signal
import statistics
import subprocess
import sys
import tempfile

import psutil
import z3

from checks import freeze
from core.math import identity, load
from formal import kernel
from tests.p7 import m4_scale as scale
from tests.p7.research_matrix import check, save
from tests.p7.unweighted import ROOT, PIN

SCHEMA = "orproof.m4.scale.v1"
SIZES = (12, 32, 64)
SEEDS = (501, 502, 503)
LIMITS = dict(wall_ms=30000, sample_ms=20, rss_bytes=4*1024**3, threads=1, tolerance=0)


def manifest():
    audit = freeze.verify(expect=PIN)
    check(audit["status"] == "unchanged", "protected source drift")
    hardware = dict(platform=platform.platform(), processor=platform.processor(),
                    cpu=os.cpu_count(), memory=psutil.virtual_memory().total)
    jobs = []
    for j, n in enumerate(SIZES):
        for k, seed in enumerate(SEEDS):
            models = scale.draw(n, seed)
            rows = [r for s in models[1]["scenarios"] for r in s["rows"]]
            offset = (j + 2*k) % len(scale.ARMS)
            order = scale.ARMS[offset:] + scale.ARMS[:offset]
            jobs.append(dict(n=n, seed=seed, arms=list(order), rows=len(rows),
                             nonzero=sum(x != 0 for r in rows for x in r["coefficients"]),
                             input=identity(SCHEMA, models)))
    return dict(schema=SCHEMA, baseline=PIN, inventory=audit["current"], hardware=hardware,
                python=platform.python_version(), z3=z3.get_version_string(),
                limits=LIMITS, jobs=jobs, ratio=1, revisions=2, acceptance="open")


def grid(plan):
    for task in plan["jobs"]:
        for arm in task["arms"]:
            yield task, arm


def supervise(models, arm, limits):
    start = scale.CLOCK()
    stop = start + limits["wall_ms"]*1000000
    peak = samples = misses = children = 0
    reason = None
    state = {}
    env = dict(os.environ, PYTHONHASHSEED="0", LEAN_NUM_THREADS=str(limits["threads"]),
               OMP_NUM_THREADS=str(limits["threads"]))
    with tempfile.TemporaryFile() as src, tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        src.write(scale.encode(models))
        size = src.tell()
        src.seek(0)
        cmd = [sys.executable, "-B", "-m", __spec__.name, "worker", arm, str(start)]
        with subprocess.Popen(cmd, stdin=src, stdout=out, stderr=err, cwd=ROOT, env=env,
                              start_new_session=True) as proc:
            try:
                root = psutil.Process(proc.pid)
                while proc.poll() is None:
                    try:
                        group = [root, *root.children(recursive=True)]
                        rss = sum(p.memory_info().rss for p in group)
                        peak = max(peak, rss)
                        samples += 1
                        children += int(len(group) > 1)
                        if rss > limits["rss_bytes"]:
                            reason = "memory_limit"
                            break
                    except psutil.NoSuchProcess:
                        misses += 1
                    left = stop-scale.CLOCK()
                    if left <= 0:
                        reason = "timeout"
                        break
                    try:
                        proc.wait(timeout=min(left/1e9, limits["sample_ms"]/1000))
                    except subprocess.TimeoutExpired:
                        pass
            finally:
                if proc.poll() is None:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                code = proc.wait()
        out.seek(0)
        for line in out:
            if line.endswith(b"\n"):
                state = json.loads(line)
        err.seek(0)
        error = err.read().decode(errors="replace")
    elapsed = scale.CLOCK()-start
    if not reason and elapsed > limits["wall_ms"]*1000000:
        reason = "timeout"
    if not reason and (code or state.get("phase") != "checked"):
        reason = "worker_error"
    if not reason and not children:
        reason = "unmeasured"
    return dict(arm=arm, status=reason or state["status"], elapsed_ns=elapsed, input_bytes=size,
                peak_bytes=peak, samples=samples, missed=misses, child_samples=children,
                exit_code=code, state=state, error=error)


def summarize(plan, cells):
    expected = [(t["input"], t["n"], t["seed"], a) for t, a in grid(plan)]
    check([(c["input"], c["n"], c["seed"], c["arm"]) for c in cells] == expected, "missing or reordered observation")
    accepted = [c for c in cells if c["status"] == "accepted"]
    paired = {(c["input"], c["arm"]): c for c in accepted}
    summary = []
    for n in SIZES:
        for arm in scale.ARMS:
            series = [c for c in cells if c["n"] == n and c["arm"] == arm]
            good = [c for c in series if c["status"] == "accepted"]
            def median(fn):
                return statistics.median(map(fn, good)) if good else None
            def total(cell, key):
                return sum(r[key] for r in cell["state"]["metrics"])
            delta = []
            for c in good:
                ref = paired.get((c["input"], "cooperative"))
                if ref:
                    check([m["cost"] for m in c["state"]["results"]] ==
                          [m["cost"] for m in ref["state"]["results"]], "inconsistent optima")
                    delta.append(c["elapsed_ns"] - ref["elapsed_ns"])
            summary.append(dict(n=n, arm=arm, count=len(series), accepted=len(good),
                                certified_candidates=2*len(good),
                                failures=[c["status"] for c in series if c["status"] != "accepted"],
                                elapsed_ns=median(lambda c:c["elapsed_ns"]),
                                peak_bytes=median(lambda c:c["peak_bytes"]),
                                first_ns=median(lambda c:c["state"]["metrics"][0]["feasible_ns"]),
                                calls=median(lambda c:total(c, "calls")),
                                propose_ns=median(lambda c:total(c, "propose_ns")),
                                proof_ns=median(lambda c:total(c, "certificate_ns")+c["state"]["generation_ns"]),
                                audit_ns=median(lambda c:c["state"]["audit_ns"]),
                                paired_delta_ns=delta))
    return summary


def run(directory, pin):
    plan = load(directory/"plan.json")
    check(identity(SCHEMA, plan) == pin and manifest() == plan, "changed plan or platform")
    psutil.Process().children(recursive=True)
    before = scale.CLOCK()
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT, "build", "ORProof.Gap", "ORProof.SymbolicMap").check_returncode()
    setup_ns = scale.CLOCK()-before
    target = directory/"first"
    target.mkdir()
    cells = []
    for task, arm in grid(plan):
        models = scale.draw(task["n"], task["seed"])
        check(identity(SCHEMA, models) == task["input"], "input drift")
        row = supervise(models, arm, plan["limits"])
        row.update(n=task["n"], seed=task["seed"], input=task["input"])
        save(target/f"{len(cells):03}-{arm}.json", row)
        cells.append(row)
        print(len(cells), row["n"], arm, row["status"], round(row["elapsed_ns"]/1e9, 3), flush=True)
    check(manifest() == plan, "changed plan during run")
    report = dict(plan=pin, lean=version, setup_ns=setup_ns, cells=cells, summary=summarize(plan, cells))
    save(target/"report.json", report)
    print(identity(SCHEMA, report))
    return 0 if all(c["status"] == "accepted" for c in cells) else 2


def main():
    if sys.argv[1:2] == ["worker"]:
        z3.set_param("parallel.enable", False)
        scale.research(json.load(sys.stdin), sys.argv[2], int(sys.argv[3]),
                       lambda x:print(json.dumps(x), flush=True))
        return 0
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--plan")
    args = parser.parse_args()
    if args.plan:
        return run(args.directory, args.plan)
    plan = manifest()
    args.directory.mkdir(parents=True)
    save(args.directory/"plan.json", plan)
    print(identity(SCHEMA, plan))


if __name__ == "__main__":
    raise SystemExit(main())
