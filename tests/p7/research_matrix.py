"""Pre-register and rerun a crossed M3 experiment using only the frozen search and Lean APIs."""
import argparse
import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import tempfile
import time

import psutil

from checks import freeze
from core.math import identity, load
from core.synthesis.ablation import MODES, outcomes, propose
from core.synthesis.gap import _search
from core.synthesis.reformulation import POLICY
from formal.gap import _certify
from frontends import gap_ablation as gap
from tests.p7.unweighted import PIN, ROOT

CONTROLS = ("full", "no_lookup", "no_reformulation", "no_reuse")
INPUTS = ("examples/gap/capacity.json", "examples/gap/cover.json", "examples/p7/session/sourcing.json")
SCHEMA = "orproof.m3.matrix.v1"
LIMITS = dict(rules=64, wall_ms=120000, sampled_rss_bytes=4*1024**3, period_ms=20, lean_threads=1)


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def manifest():
    check(freeze.verify(expect=PIN)["status"] == "unchanged", "source drift")
    specs = [load(ROOT/name) for name in INPUTS]
    tasks = [dict(path=name, parent=gap.Study(spec).parent, spec=spec) for name, spec in zip(INPUTS, specs)]
    check(len({t["parent"] for t in tasks}) == len(tasks), "duplicate task")
    return dict(schema=SCHEMA, baseline=PIN, controller=gap.sha256(Path(__file__).read_bytes()).hexdigest(),
                tasks=tasks, modes=list(MODES), controls=list(CONTROLS), limits=LIMITS, catalog=load(gap.CATALOG),
                policy=POLICY, hints=[], selection=["cost", "steps", "route"], python=sys.version,
                platform=platform.platform(), psutil=psutil.__version__, proof="lean.instance.ratio")


def switches(control):
    check(control in CONTROLS, "unknown control")
    return dict(lookup=control != "no_lookup", reformulate=control != "no_reformulation",
                reuse=control != "no_reuse")


def generate(spec, mode, control, catalog, rules, observe=None, phase=None):
    flags = switches(control)
    plan = propose(spec, mode, "full" if flags["lookup"] else "no_lookup", catalog)
    trace = _search(spec, actions=plan["actions"], budget=rules, observe=observe, phase=phase,
                    reformulate=flags["reformulate"], reuse=flags["reuse"])
    return plan, trace


def worker(request, start, emit):
    def now():
        return time.monotonic_ns()-start

    times = dict(start_ns=now(), first_feasible_ns=None, curve=[], reformulation_ns=[])
    last = None

    def observe(name, evidence):
        if not isinstance(evidence, dict) or "execution" not in evidence or "value" not in evidence:
            return
        curve = times["curve"]
        if not curve or evidence["value"] < curve[-1]["cost"]:
            at = now()
            if not curve:
                times["first_feasible_ns"] = at
            curve.append(dict(rule=name, at_ns=at, cost=evidence["value"]))

    def phase(name):
        nonlocal last
        at = now()
        if name == "start":
            times["reformulation_ns"].append({})
        else:
            times["reformulation_ns"][-1][name] = at-last
        last = at

    plan, trace = generate(**request, observe=observe, phase=phase)
    times["generation_ns"] = now()-times["start_ns"]
    emit(dict(phase="generated", plan=plan, times=times, trace=trace))
    before = now()

    def emitted():
        times["emit_ns"] = now()-before

    checked = _certify(request["spec"], trace, emitted=emitted)
    end = now()
    times["verification_ns"] = end-before-times["emit_ns"]
    times["certified_ns"] = end if checked["status"] == "proved" else None
    emit(dict(phase="checked", plan=plan, trace=checked, result=outcomes(plan, checked), times=times))


def supervise(request, limits):
    # Trusted local inputs only. Sampled RSS is not a kernel memory guarantee.
    env = dict(os.environ, LEAN_NUM_THREADS=str(limits["lean_threads"]), PYTHONHASHSEED="0")
    peak = samples = misses = children = 0
    reason = state = None
    with tempfile.TemporaryFile() as src, tempfile.TemporaryFile() as dst, tempfile.TemporaryFile() as err:
        src.write(json.dumps(request).encode())
        src.seek(0)
        start = time.monotonic_ns()
        deadline = start + limits["wall_ms"]*10**6
        with subprocess.Popen([sys.executable, "-B", "-m", __spec__.name, "worker", str(start)],
                              stdin=src, stdout=dst, stderr=err, env=env, cwd=ROOT,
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
                        if rss > limits["sampled_rss_bytes"]:
                            reason = "memory_limit"
                            break
                    except psutil.NoSuchProcess:
                        misses += 1
                    remaining = deadline-time.monotonic_ns()
                    if remaining <= 0:
                        reason = "timeout"
                        break
                    try:
                        proc.wait(timeout=min(limits["period_ms"]/1000, remaining/1e9))
                    except subprocess.TimeoutExpired:
                        pass
            finally:
                if proc.poll() is None:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                code = proc.wait()
        elapsed = time.monotonic_ns()-start
        if elapsed > limits["wall_ms"]*10**6 and not reason:
            reason = "timeout"
        dst.seek(0)
        for line in dst:
            if line.endswith(b"\n"):
                state = json.loads(line)
        err.seek(0)
        error = err.read().decode(errors="replace")
    if not reason and (code or not state or state.get("phase") != "checked"):
        reason = "worker_error"
    state = state or {}
    times = state.pop("times", {})
    if reason:
        state.pop("result", None)
    return state, dict(elapsed_ns=elapsed, peak_sampled_bytes=peak or None, samples=samples, missed=misses,
                       with_children=children, exit_code=code, interruption=reason, error=error, times=times)


def grid(plan):
    for task in plan["tasks"]:
        for control in plan["controls"]:
            for mode in plan["modes"]:
                yield task, mode, control


def summary(plan, cells):
    expected = [(t["parent"], m, c) for t, m, c in grid(plan)]
    check([(r["task"], r["mode"], r["control"]) for r in cells] == expected, "missing or reordered cells")
    report = gap.summarize(cells)
    report["reformulation"] = gap._map_pairs(cells)
    return report


def save(path, data):
    with path.open("x", encoding="utf8") as stream:
        json.dump(data, stream, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        stream.write("\n")


def run(plan, directory):
    check(os.name == "posix", "POSIX process group required")
    psutil.Process().children(recursive=True)
    directory.mkdir()
    save(directory/"plan.json", plan)
    cells, observations = [], []
    for index, (task, mode, control) in enumerate(grid(plan)):
        check(manifest() == plan, "input or implementation drift")
        state, observation = supervise(dict(spec=task["spec"], mode=mode, control=control,
                                           catalog=plan["catalog"], rules=plan["limits"]["rules"]), plan["limits"])
        reason = observation["interruption"]
        if not reason:
            trace = state["trace"]
            check(trace["parent"] == task["parent"] and trace["graph"]["budget"] == plan["limits"]["rules"],
                  "worker changed host or budget")
        row = dict(task=task["parent"], mode=mode, control=control, status=reason or trace["status"], evidence=state)
        cells.append(row)
        observations.append(observation)
        save(directory/f"{index:02d}.json", dict(cell=row, observation=observation))
        print(index, task["path"], mode, control, row["status"], flush=True)
    check(manifest() == plan, "changed during run")
    evidence = dict(plan=plan, cells=cells, summary=summary(plan, cells))
    return dict(evidence=evidence, observations=observations)


def read_prior(path, digest, plan):
    report = json.loads(path.read_bytes())
    check(identity(SCHEMA, report) == digest, "wrong independent report digest")
    ev = report["evidence"]
    check(ev["plan"] == plan and len(report["observations"]) == len(ev["cells"])
          and summary(plan, ev["cells"]) == ev["summary"], "changed plan or incomplete report")
    return ev


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--plan")
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args()
    plan = manifest()
    pin = identity("m3.plan", plan)
    if not args.output:
        check(not (args.plan or args.replay or args.expect), "missing new output directory")
        print(pin)
        return 0
    check(args.plan == pin and bool(args.replay) == bool(args.expect), "plan mismatch or missing report/digest")
    prior = read_prior(args.replay, args.expect, plan) if args.replay else None
    report = run(plan, args.output)
    save(args.output/"report.json", report)
    evidence = report["evidence"]
    print(json.dumps(dict(receipt=identity(SCHEMA, report), evidence=identity("m3.evidence", evidence))))
    if prior is not None:
        check(prior == evidence, "different replay evidence")
    complete = all(r["status"] in ("open", "proved") for r in evidence["cells"])
    agree = all(r["agreement"] is True for r in evidence["summary"]["reformulation"])
    measured = all(r['with_children'] > 0 for r in report['observations'])
    return 0 if complete and agree and measured else 2


if __name__ == "__main__":
    if sys.argv[1:2] == ["worker"]:
        worker(json.load(sys.stdin), int(sys.argv[2]), lambda state: print(json.dumps(state), flush=True))
    else:
        raise SystemExit(main())
