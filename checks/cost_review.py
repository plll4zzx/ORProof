"""Independently re-execute an observed revision chain and audit cost accounting."""
import argparse
from collections import Counter, defaultdict
from contextlib import contextmanager
from importlib.metadata import version
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from checks.freeze import verify
from core.math import fields, identity
from core.program import run
from core.wire import MODULE, REPORT
from formal import kernel, revision, vector_task
from frontends.task import check_changes, compile_task

SOURCE = "orproof.task-cost.v1"
TIMED = "orproof.task-cost.v2"
SCHEMA = "orproof.task-cost-review.v1"
MODES = ("cold", "incremental")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def natural(n):
    return type(n) is int and n >= 0


def samples(memory, commands):
    fields(memory, "/memory", ("samples", "missed", "lean_samples", "sampled_rss_bytes",
                               "host_rss_bytes", "descendants_rss_bytes", "lean_rss_bytes"))
    n, missed, hits = (memory[k] for k in ("samples", "missed", "lean_samples"))
    require(all(map(natural, (n, missed, hits))) and 0 < n and hits <= n, "invalid sample counts")
    peak, host = memory["sampled_rss_bytes"], memory["host_rss_bytes"]
    children, lean = memory["descendants_rss_bytes"], memory["lean_rss_bytes"]
    require(all(x is None or (natural(x) and x > 0) for x in (children, lean)), "invalid process peaks")
    children, lean = children or 0, lean or 0
    require(natural(peak) and natural(host) and host > 0 and lean <= children and
            (lean > 0) == (hits > 0) and (not commands or hits > 0) and
            max(host, children) <= peak <= host+children, "inconsistent memory samples")


def measurements(row):
    times = [row[k] for k in ("compile_ns", "execute_ns", "verify_ns", "wall_ns")]
    require(all(map(natural, times)) and sum(times[:3]) == times[-1] > 0, "inconsistent durations")
    samples(row["memory"], row["counts"]["lake_commands"])


def reduce_scans(row):
    """Recompute the peak over actual simultaneous readings, including missed scans."""
    memory = row["memory"]
    require(type(memory) is dict, "missing observations")
    summary = {k:v for k,v in memory.items() if k not in ("scans", "window_ns", "truncated")}
    measurements(dict(row, memory=summary))
    scans, window = memory["scans"], memory["window_ns"]
    require(memory["truncated"] is False and type(scans) is list and natural(window) and
            window >= row["wall_ns"] and len(scans) == summary["samples"] + summary["missed"],
            "missing or truncated scans")
    end = valid = hits = lean_peak = host_peak = tree_peak = peak = 0
    witness = None
    during = 0
    for i, scan in enumerate(scans):
        require(type(scan) is list and len(scan) in (2,5) and all(map(natural, scan))
                and end <= scan[0] < scan[1] <= window, "scan interval")
        begin, end = scan[:2]
        if len(scan) == 2:
            continue
        host, children, lean = scan[2:]
        require(host > 0 and lean <= children, "scan RSS")
        valid += 1
        hits += int(lean > 0)
        during += int(lean > 0 and begin < row["wall_ns"] and end > row["compile_ns"]+row["execute_ns"])
        host_peak = max(host_peak, host)
        tree_peak = max(tree_peak, children)
        lean_peak = max(lean_peak, lean)
        if host + children > peak:
            peak, witness = host + children, i
    require(valid == summary["samples"] and hits == summary["lean_samples"]
            and (not row["counts"]["lake_commands"] or during > 0), "scan coverage")
    require((peak, host_peak, tree_peak or None, lean_peak or None) ==
            tuple(summary[k] for k in ("sampled_rss_bytes","host_rss_bytes","descendants_rss_bytes","lean_rss_bytes")),
            "different scan peaks")
    return dict(peak_scan=witness, peak_bytes=peak, verification_lean_scans=during,
                samples=valid, missed=len(scans)-valid)


@contextmanager
def launches():
    """Observe child creation and yielded decisions below the proof API."""
    require(sys.getprofile() is None and kernel.transport.get() is None, "local review required")
    commands = []
    visits = defaultdict(list)
    def profile(frame, event, arg):
        if event == "call" and frame.f_code is subprocess.Popen.__init__.__code__:
            commands.append(tuple(map(str, frame.f_locals["args"])))
        if (event == "return" and type(arg) is dict and frame.f_code.co_name == "points" and
                frame.f_globals["__name__"] == "core.problem.domain"):
            host = frame.f_back
            visits[host.f_globals["__name__"]+"."+host.f_code.co_name].append(arg)
    sys.setprofile(profile)
    try:
        yield commands, visits
    finally:
        sys.setprofile(None)


def command_counts(commands):
    modules = 0
    for cmd in commands:
        require(len(cmd) >= 2 and Path(cmd[0]).name.lower() in ("lake", "lake.exe"), "unexpected subprocess")
        if cmd[1] == "build":
            require(cmd[2:] in (("ORProof",), ("ORProof.VectorTask",)), "unexpected build")
        elif cmd[1:] != ("env", "lean", "--version"):
            require(len(cmd) == 4 and cmd[1:3] == ("env", "lean") and
                    Path(cmd[-1]).name == "Replay.lean", "unexpected Lean command")
            modules += 1
    return len(commands), modules


def coverage(visits, variable, size):
    require(0 <= size <= 8, "vector size")
    expected = Counter(product(range(2), repeat=size))
    require(set(visits) == {"core.contracts.check.check_exit", "core.analysis.evidence.compare",
                            "formal.revision.render"}, "enumeration routes")
    for rows in visits.values():
        require(all(set(p) == {variable} and all(type(x) is int for x in p[variable]) for p in rows) and
                Counter(tuple(p[variable]) for p in rows) == expected, "missing or repeated decision")
    return {path: 1 for path in visits}


def regenerate(current, prove, work, mode, index, *, record=None):
    require(vector_task.applies(current) and not current.analysis.computation.oracles and
            not any(b.op == "frontier" for p in current.revision.program.procedures for b in p.blocks),
            "unsupported cost review")
    with launches() as (commands, visits):
        execution = run(current.revision.program, current.analysis, current.instance, limit=256)
        proof = prove(current, execution)
    lake, modules = command_counts(commands)
    require(len(work) == index+1, "missing proof work")
    effort = work[index]
    local = proof["local"]
    goals = {n["site"]: n for n in local["goals"]}
    reused, checked = effort["reused"], effort["rechecked"]
    require(len(goals) == len(local["goals"]) and Counter(reused+checked) == Counter(goals.keys()) and
            effort["revision"] == current.id and effort["cold"] is (mode == "cold") and
            (not reused or (mode == "incremental" and index > 0)), "local proof coverage")
    require(modules in (len(effort["modules"]), len(effort["modules"])+1) and
            (mode != "cold" or modules == len(effort["modules"])+1), "module coverage")
    name = current.instance.problem.decisions[0].name
    size = len(execution["output"]["point"][name])
    passes = coverage(visits, name, size)
    points = 2 ** size
    require(proof["checked_points"] == execution["exit"]["checked_points"] == points and
            execution["counts"]["solver_calls"] == 0, "solver or point coverage")
    counts = dict(local_goals=len(goals), reused=len(reused), rechecked=len(checked), open_local=local["pending"],
                  instance_declarations=len(proof["axioms"]), lean_modules=modules, lake_commands=lake,
                  solver_calls=0, points_per_pass=points, finite_optimization_calls=len(passes)-1,
                  enumerations=passes)
    if record is not None:
        # decision_domain visits the first coordinate fastest. Check order
        # against the observed yields in addition to the coverage multiset.
        order = [[(i >> j) & 1 for j in range(size)] for i in range(points)]
        require(all([list(p[name]) for p in rows] == order for rows in visits.values()),
                "different decision order")
        record.update(compiled=current.index(), execution=execution, proof=proof, work=effort,
                      order=order)
    return dict(index=index, status="observed", revision=current.id, task=current.task_ref,
                program=current.revision.program.id, execution=identity("execution", execution),
                proof=identity("proof", proof), verdict=proof["status"], toolchain=proof["toolchain"], counts=counts)


def validate(report, pin, baseline, sources, manifest, changes):
    require(type(report) is dict, "measurement object")
    schema = report.get("schema")
    require(schema in (SOURCE, TIMED) and
            report.get("id") == pin == identity(schema, {k: v for k,v in report.items() if k != "id"}),
            "measurement identity")
    n = len(changes)+1
    require(type(report["period_ms"]) is int and 1 <= report["period_ms"] <= 1000, "sampling interval")
    expected = dict(schema=schema, status="observed", comparisons=["equal"]*n, stable=True,
                    request=identity("cost-input", [manifest, changes]), baseline=baseline, sources=sources,
                    python=sys.version, platform=sys.platform, psutil=version("psutil"),
                    profiler=kernel.digest(Path(__file__).with_name("task_cost.py").read_text(encoding="utf8")),
                    memory="timed_sum_rss_bytes" if schema == TIMED else "sampled_sum_rss_bytes",
                    cache="in_process_proof_only",
                    scope="local_integer_vector", acceptance="open")
    metadata = {k: v for k,v in report.items() if k not in ("id", "period_ms", "attempts")}
    require(identity(SCHEMA, metadata) == identity(SCHEMA, expected), "study scope or incomplete measurement")
    attempts = report["attempts"]
    fields(attempts, "/attempts", MODES)
    for mode in MODES:
        rows = attempts[mode]
        require(type(rows) is list and len(rows) == n, "missing or additional revision")
        scans = 0
        for index, row in enumerate(rows):
            require(row["status"] == "observed" and row["index"] == index, "failed or out of order")
            if schema == TIMED:
                reduce_scans(row)
                scans += len(row["memory"]["scans"])
                require(scans <= 24000, "sample capacity")
            else:
                measurements(row)
    return attempts


def review(root, manifest, changes, report, pin, baseline, *, documents=None, records=None):
    check_changes(changes)
    require(changes, "revision chain required")
    before = verify(expect=baseline)
    require(before["status"] == "unchanged", "source drift")
    attempts = validate(report, pin, baseline, before["current"], manifest, changes)
    checked, full = {}, {}
    for mode in MODES:
        work = []
        prove = revision.verifier(cold=mode == "cold", work=work)
        checked[mode], full[mode] = [], []
        for i, change in enumerate([None]+changes):
            current = compile_task(root, manifest, documents=documents) if not i else current.revise(change)
            if records is None:
                expected = regenerate(current, prove, work, mode, i)
            else:
                record = {}
                expected = regenerate(current, prove, work, mode, i, record=record)
                full[mode].append(record)
            observed = {k: v for k, v in attempts[mode][i].items()
                        if k not in ("compile_ns", "execute_ns", "verify_ns", "wall_ns", "memory")}
            require(identity(SCHEMA, observed) == identity(SCHEMA, expected), "different execution, proof or counts")
            checked[mode].append(expected)
    for a, b in zip(checked["cold"], checked["incremental"]):
        require(all(a[k] == b[k] for k in a if k != "counts"), "different mathematical result")
    require(verify(expect=baseline)["current"] == before["current"], "sources changed during review")
    if records is not None:
        records.update(full)
    result = dict(schema=SCHEMA, status="rechecked", report=pin, baseline=baseline, checked=checked,
                  durations="consistency_only", memory="sample_consistency_only",
                  enumerations="all_binary_decisions_per_route", acceptance="open")
    if report.get("schema") == TIMED:
        result.update(memory="sample_peaks_recomputed",
                      reductions={mode:[reduce_scans(row) for row in attempts[mode]] for mode in MODES})
    return dict(result, id=identity(SCHEMA, result))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    for key in ("changes", "report", "output"):
        parser.add_argument("--"+key, type=Path, required=True)
    parser.add_argument("--expect", required=True)
    parser.add_argument("--baseline", required=True)
    args = parser.parse_args(argv)
    try:
        result = review(args.root.resolve(), MODULE.load(args.task, "/task"), MODULE.load(args.changes, "/changes"),
                        REPORT.load(args.report, "/report"), args.expect, args.baseline)
        data = REPORT.encode(result, "/review", newline=True)
        with args.output.open("xb") as out:
            out.write(data)
        print(json.dumps({k: result[k] for k in ("id", "status", "durations", "memory", "acceptance")}))
        return 0
    except (ImportError, KeyError, TypeError, ValueError, OSError, RuntimeError, subprocess.SubprocessError):
        print(json.dumps(dict(status="rejected", acceptance="open")))
        return 1


if __name__ == "__main__":
    sys.exit(main())
