"""Observe paired cold and incremental reviews of a local vector revision chain."""
import argparse
from collections import Counter
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
from threading import Event, Thread
from time import monotonic_ns

from checks.freeze import verify
from core.math import identity, loads
from core.problem.domain import decision_domain
from core.program import run
from core.wire import MODULE, REPORT
from formal import kernel, revision, vector_task
from frontends.task import check_changes, compile_task

SCHEMA = "orproof.task-cost.v2"
MODES = ("incremental", "cold")
SAMPLE_LIMIT = 24000  # Per worker, across revisions. Never silently truncate a complete observation.


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Peak:
    """Simultaneous RSS samples. Shared pages can count more than once."""
    def __init__(self):
        self.samples = self.missed = self.lean_samples = 0
        self.peak = self.host = self.children = self.lean = 0

    def observe(self, host, children, lean):
        require(0 <= lean <= children and host > 0, "invalid RSS")
        self.samples += 1
        self.lean_samples += int(lean > 0)
        self.host = max(self.host, host)
        self.children = max(self.children, children)
        self.lean = max(self.lean, lean)
        self.peak = max(self.peak, host+children)

    def covered(self, commands):
        return self.samples > 0 and (not commands or self.lean_samples > 0)

    def report(self):
        return dict(samples=self.samples, missed=self.missed, lean_samples=self.lean_samples,
                    sampled_rss_bytes=self.peak or None, host_rss_bytes=self.host or None,
                    descendants_rss_bytes=self.children or None, lean_rss_bytes=self.lean or None)


class Timeline(Peak):
    """Keep relative scan intervals and three RSS readings, never OS identities."""
    def __init__(self, start, capacity):
        super().__init__()
        self.start, self.capacity = start, capacity
        self.rows = []
        self.truncated = False

    def covered(self, commands):
        return not self.truncated and super().covered(commands)

    def report(self):
        return dict(super().report(), scans=self.rows, truncated=self.truncated,
                    window_ns=monotonic_ns()-self.start)


@contextmanager
def sample(period_ms, *, start=None, capacity=None):
    import psutil
    require(start is None or type(capacity) is int and capacity >= 0, "sample capacity")
    stats = Peak() if start is None else Timeline(start, capacity)
    stop = Event()
    host = psutil.Process()

    def collect():
        while True:
            if start is not None and len(stats.rows) >= capacity:
                stats.truncated = True
                break
            began = monotonic_ns()
            readings = []
            try:
                own = host.memory_info().rss
                lean = total = 0
                for child in host.children(recursive=True):
                    resident = child.memory_info().rss
                    total += resident
                    if child.name().lower() in ("lean", "lean.exe"):
                        lean += resident
                stats.observe(own, total, lean)
                readings = [own, total, lean]
            except (OSError, psutil.Error, ValueError):
                stats.missed += 1
            if start is not None:
                stats.rows.append([began-start, monotonic_ns()-start, *readings])
            if stop.wait(period_ms/1000):
                break

    def monitor():
        try:
            collect()
        finally:
            if start is not None and not stop.is_set():
                stats.truncated = True

    sampler = Thread(target=monitor, daemon=True)
    sampler.start()
    try:
        yield stats
    finally:
        stop.set()
        sampler.join()


@contextmanager
def operations():
    """Observe actual calls, including checks whose result is later reused."""
    require(sys.getprofile() is None, "profiler already active")
    counts = Counter()

    def record(frame, event, value):
        if event != "call":
            return
        code = frame.f_code
        if code is decision_domain.__code__:
            caller = frame.f_back
            counts["box:"+caller.f_globals["__name__"]+"."+caller.f_code.co_name] += 1
        elif code is kernel.audited_module.__code__:
            counts["lean_modules"] += 1
        elif code is kernel.lake.__code__:
            counts["lake_commands"] += 1
    sys.setprofile(record)
    try:
        yield counts
    finally:
        sys.setprofile(None)


def accounting(execution, proof, work, counts):
    local = proof["local"]
    goals = [n["site"] for n in local["goals"]]
    reused, checked = work["reused"], work["rechecked"]
    require(work["revision"] == proof["revision"] and len(goals) == len(set(goals)) and
            Counter(goals) == Counter(reused+checked) and (not work["cold"] or not reused),
            "unaccounted local goals")
    calls = execution["counts"]["solver_calls"]
    require(calls == 0 and calls == sum(phase["solver_calls"] for phase in execution["cost"]["phases"].values()),
            "solver charges disagree")
    passes = {k[4:]: v for k, v in counts.items() if k.startswith("box:")}
    require(passes == {"core.contracts.check.check_exit": 1, "core.analysis.evidence.compare": 1,
                       "formal.revision.render": 1}, "unclassified enumeration")
    require(execution["exit"]["checked_points"] == proof["checked_points"], "point coverage")
    return dict(local_goals=len(goals), reused=len(reused), rechecked=len(checked),
                open_local=local["pending"], instance_declarations=len(proof["axioms"]),
                lean_modules=counts["lean_modules"], lake_commands=counts["lake_commands"],
                solver_calls=calls, enumerations=passes, points_per_pass=proof["checked_points"],
                finite_optimization_calls=passes["core.contracts.check.check_exit"]+passes["core.analysis.evidence.compare"])


def observe(root, manifest, changes, mode, period_ms, *, retain=False, emit=None):
    check_changes(changes)
    require(mode in MODES and changes, "expected changes and a review mode")
    rows, work = [], []
    remaining = SAMPLE_LIMIT
    prove = revision.verifier(cold=mode == "cold", work=work)
    for i, change in enumerate([None]+changes):
        peak = counts = execution = None
        stage = "compile"
        start = monotonic_ns()
        try:
            options = dict(start=start, capacity=remaining) if retain else {}
            with sample(period_ms, **options) as peak:
                current = compile_task(root, manifest) if not i else current.revise(change)
                require(vector_task.applies(current) and not current.analysis.computation.oracles and
                        not any(b.op == "frontier" for p in current.revision.program.procedures for b in p.blocks),
                        "direct local integer vector required")
                stage = "execute"
                compiled = monotonic_ns()
                with operations() as counts:
                    execution = run(current.revision.program, current.analysis, current.instance, limit=256)
                    stage = "verify"
                    executed = monotonic_ns()
                    proof = prove(current, execution)
                verified = monotonic_ns()
                stage = "account"
                require(len(work) == i+1, "missing local proof accounting")
                costs = accounting(execution, proof, work[-1], counts)
            if retain:
                remaining -= len(peak.rows)
            measured = peak.covered(costs["lake_commands"])
            if retain and costs["lake_commands"]:
                measured = measured and any(len(scan) == 5 and scan[4] > 0 and
                                            scan[0] < verified-start and scan[1] > executed-start
                                            for scan in peak.rows)
            rows.append(dict(index=i, task=current.task_ref, revision=current.id, program=current.revision.program.id,
                             execution=identity("execution", execution), proof=identity("proof", proof),
                             verdict=proof["status"], toolchain=proof["toolchain"], counts=costs,
                             compile_ns=compiled-start, execute_ns=executed-compiled, verify_ns=verified-executed,
                             wall_ns=verified-start, memory=peak.report(), status="observed" if measured else "partial"))
        except (ValueError, OSError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
            failed = dict(index=i, status="failed", stage=stage, reason=type(exc).__name__,
                          prefix=identity("cost-input", [manifest, changes[:i]]),
                          wall_ns=monotonic_ns()-start, memory=peak.report() if peak else None)
            if stage != "compile":
                failed.update(task=current.task_ref, revision=current.id, program=current.revision.program.id)
            if counts is not None:
                failed["started"] = dict(counts)
            if execution is not None:
                failed["execution"] = identity("execution", execution)
            rows.append(failed)
        if emit is not None:
            emit(rows[-1])
        if rows[-1]["status"] == "failed":
            break
    return rows


def pair(attempts, length):
    results = []
    for i in range(length):
        rows = [attempts[mode][i] if i < len(attempts[mode]) else None for mode in MODES]
        if any(not row or row["index"] != i or row["status"] not in ("observed", "partial") for row in rows):
            results.append("incomplete")
            continue
        a, b = rows
        same = all(a[k] == b[k] for k in ("revision", "task", "program", "execution", "proof", "toolchain", "verdict"))
        results.append("equal" if same else "mismatch")
    return results


def _start(request):
    return identity("cost-stream.v1", [request[k] for k in ("manifest","changes","mode","period_ms")])


def _frame(previous, row):
    return dict(row=row, head=identity("cost-step.v1", [previous,row]))


def worker():
    request = loads(sys.stdin.buffer.read().decode("utf8"))
    head = _start(request)

    def send(record):
        sys.stdout.buffer.write(REPORT.encode(record, "/frame", newline=True))
        sys.stdout.buffer.flush()

    def emit(row):
        nonlocal head
        frame = _frame(head, row)
        send(frame)
        head = frame["head"]

    rows = observe(Path(request["root"]), request["manifest"], request["changes"],
                   request["mode"], request["period_ms"], retain=True, emit=emit)
    send(dict(end=len(rows), head=head))


def recover(request, result):
    """Retain only contiguous flushed rows. No worker failure can complete a study."""
    rows = []
    head = _start(request)
    total = len(request["changes"])+1
    closed = False
    reason = "missing_end"
    for raw in result.stdout.splitlines(keepends=True):
        try:
            require(not closed and raw.endswith(b"\n"), "trailing or torn frame")
            frame = REPORT.parse(REPORT.text(raw, "/frame"), "/frame")
            if type(frame) is dict and "end" in frame:
                require(type(frame["end"]) is int and frame == dict(end=len(rows),head=head) and
                        (len(rows) == total or rows and rows[-1]["status"] == "failed"), "invalid end")
                closed = True
                continue
            row = frame["row"]
            require(type(row) is dict and type(row["index"]) is int and row["index"] == len(rows) < total
                    and row["status"] in ("observed","partial","failed")
                    and (not rows or rows[-1]["status"] != "failed") and frame == _frame(head,row),
                    "invalid ordering or content")
            if row["status"] == "failed":
                require(row["prefix"] == identity("cost-input", [request["manifest"],
                                                                 request["changes"][:len(rows)]])
                        and row["stage"] in ("compile", "execute", "verify", "account"), "wrong failure scope")
            else:
                keys = ("revision","task","program","execution","proof","toolchain","verdict")
                require(all(type(row[k]) is str and row[k] for k in keys) and
                        type(row["counts"]) is dict and type(row["counts"]["lake_commands"]) is int and
                        row["counts"]["lake_commands"] >= 0 and type(row["memory"]) is dict and
                        all(type(row[k]) is int and row[k] >= 0 for k in
                            ("compile_ns","execute_ns","verify_ns","wall_ns")) and
                        row["compile_ns"]+row["execute_ns"]+row["verify_ns"] == row["wall_ns"],
                        "incomplete comparison")
                if row["status"] == "observed":
                    mem = row["memory"]
                    require(mem["truncated"] is False and type(mem["scans"]) is list and
                            len(mem["scans"]) == mem["samples"]+mem["missed"] and mem["samples"] > 0 and
                            (not row["counts"]["lake_commands"] or mem["lean_samples"] > 0),
                            "missing observations")
            head = frame["head"]
            rows.append(row)
        except (ValueError, KeyError, TypeError, RecursionError):
            reason = "invalid_frame"
            break
    else:
        if closed and not result.returncode:
            return rows, None
        if closed:
            reason = "exit_after_end"
    index = len(rows)
    failure = dict(exit_code=result.returncode, reason=reason, retained=index, head=head)
    if index < total and (not rows or rows[-1]["status"] != "failed"):
        rows.append(dict(index=index, status="failed", stage="worker", exit_code=result.returncode,
                         prefix=identity("cost-input", [request["manifest"],request["changes"][:index]])))
    return rows, failure


def collect(root, manifest, changes, period_ms):
    import psutil
    check_changes(changes)
    require(changes and type(period_ms) is int and 1 <= period_ms <= 1000,
            "expected edits and a sampling interval of 1 to 1000 ms")
    source = verify()
    require(source["status"] == "unchanged", "protected source drift")
    attempts, failures = {}, {}
    for mode in MODES:
        request = dict(root=str(root), manifest=manifest, changes=changes, mode=mode, period_ms=period_ms)
        try:
            result = subprocess.run([sys.executable, "-B", "-c", "from checks.task_cost import worker; worker()"],
                                    cwd=kernel.ROOT.parent, input=REPORT.encode(request, "/request"),
                                    capture_output=True)
        except OSError:
            attempts[mode] = [dict(index=0, status="failed", stage="launch",
                                   prefix=identity("cost-input", [manifest, []]))]
            failures[mode] = dict(reason="launch", retained=0, head=_start(request))
            continue
        attempts[mode], failure = recover(request, result)
        if failure is not None:
            failures[mode] = failure
    pairs = pair(attempts, len(changes)+1)
    stable = verify(expect=source["baseline"])["current"] == source["current"]
    measured = stable and not failures and all(row["status"] == "observed" for rows in attempts.values() for row in rows)
    report = dict(schema=SCHEMA, attempts=attempts, comparisons=pairs,
                  status="mismatch" if "mismatch" in pairs else
                         "incomplete" if "incomplete" in pairs or not measured else "observed",
                  request=identity("cost-input", [manifest, changes]), period_ms=period_ms,
                  baseline=source["baseline"], sources=source["current"], stable=stable,
                  python=sys.version, platform=sys.platform, psutil=psutil.__version__,
                  profiler=kernel.digest(Path(__file__).read_text(encoding="utf8")),
                  memory="timed_sum_rss_bytes", cache="in_process_proof_only",
                  scope="local_integer_vector", acceptance="open")
    if failures:
        report["worker_failures"] = failures
    return dict(report, id=identity(SCHEMA, report))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", type=Path)
    parser.add_argument("--changes", required=True, type=Path)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--period-ms", type=int, default=10)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    try:
        result = collect(args.root.resolve(), MODULE.load(args.task, "/task"),
                         MODULE.load(args.changes, "/changes"), args.period_ms)
        data = REPORT.encode(result, "/result", newline=True)
        with args.output.open("xb") as out:
            out.write(data)
        print(json.dumps({k: result[k] for k in ("status", "id", "comparisons", "acceptance")}))
        return int(result["status"] != "observed")
    except (ImportError, ValueError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        print(json.dumps(dict(status="rejected", reason=type(exc).__name__, acceptance="open")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
