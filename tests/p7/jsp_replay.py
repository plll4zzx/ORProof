"""Independent replay of both public JSP receipts. No commands, proof text or code from JSON."""
import argparse
from itertools import product
import json
from pathlib import Path
import sys

from checks.freeze import verify
from core.math import identity, load
from core.program import run
from tests.p7 import dispatch_repair, jobs, transfer
from tests.p7 import relocation
from tests.p7.evidence import (ELAPSED, ENVIRONMENT, Mismatch, access_status, compare,
                               read_report, require)
from tests.p7.jobs import J, MANIFEST, MODEL, PIN, PROGRAMS, TASK

RECEIPTS = Path(__file__).parent/"receipts"
# The original receipts predate this checker. Pin each historical inventory, including its docs.
HISTORY = {
    "primary": "42d436405a9768bdceff7c623aaff1562a5cb18ad339923668ae13bb31074fc0",
    "repair": "a534da0d52fb2d5e41585e9ab9553c1585fe612a36f4b0067794957d1ec33550",
}
BARRIERS = {"primary": ["primary_closed", "extensions_closed", "proofs_closed"],
            "repair": ["trials_closed", "selection_frozen", "retest_closed"]}
BUDGET = 2_000_000
EXTRA = 12_000_000
GRID = tuple(product((1, 2, 4, 8, 16, 32, 64, 128), (0, 1, 2, -1)))


def check_inventory(frozen, current, role):
    path = "/"+role+"/frozen"
    require(type(frozen) is dict, path, "missing source inventory")
    if identity("jsp.freeze", frozen) != HISTORY[role]:
        compare(frozen, current, path)
    # Even a pinned receipt is invalidated if any of its executable extensions drifted.
    for filename, entry in frozen["additions"].items():
        relocation.check_extension(current, filename, entry, frozen["baseline"], path+"/additions/")


def preflight(primary, repair, access):
    """Reject unsupported protocols before running any expensive local checks."""
    current = verify(expect=PIN)
    require(current["status"] == "unchanged", "/frozen", "core drift")
    if access is not None:
        require(type(access) is dict and set(access) <= set(BARRIERS), "/access", "unknown phase")
    for role, raw, schema in (("primary", primary, "orproof.jsp-study.v1"),
                              ("repair", repair, "orproof.jsp-repair.v1")):
        compare(raw.get("schema"), schema, "/"+role+"/schema")
        check_inventory(raw.get("frozen"), current, role)
        access_status((access or {}).get(role), BARRIERS[role])


def intervals(data, starts):
    """Check every operation from the original job rows using a machine event sweep."""
    n, m = data["jobs"], data["machines"]
    require(len(starts) == n*m, "/point/x", "missing operation")
    events = [[] for _ in range(m)]
    job_work, machine_work = [0]*n, [0]*m
    finish = 0
    for i, start in enumerate(starts):
        path = f"/point/x/{i}"
        require(type(start) is int and 0 <= start <= 2_000_000, path, "outside domain")
        if i % m:
            require(start >= starts[i-1]+data["duration"][i-1], path, "precedence")
        length, device = data["duration"][i], data["device"][i]
        end = start+length
        finish = max(finish, end)
        events[device].extend(((start, 1), (end, -1)))
        job_work[i//m] += length
        machine_work[device] += length
    for k, queue in enumerate(events):
        active = 0
        for _, delta in sorted(queue):  # half-open intervals, release before acquire
            active += delta
            require(0 <= active <= 1, f"/machine/{k}", "overlap")
    return finish, max(job_work), max(machine_work)


def execute(data, program, fuel=BUDGET, window=None):
    """Derive the fixed action sequence without consulting recorded actions or a winner."""
    instance = MODEL.bind(data)
    trace = run(program, TASK, instance, fuel=fuel, limit=1)
    result = dict(instance=instance.id, program=program.id, fuel=fuel, counts=trace["counts"],
                  trace=identity("execution", trace), seconds=ELAPSED, total_seconds=ELAPSED,
                  replayed=True)
    if "output" not in trace:
        diagnostic = trace.get("diagnostic", {})
        require(diagnostic.get("code") == "E_FUEL", "/diagnostic", "unexpected execution failure")
        return dict(result, status="incomplete", diagnostic=diagnostic)
    point = trace["output"]["point"]
    value, job, machine = intervals(data, point["x"])
    lower = max(job, machine)
    checked = trace["exit"]
    require(checked["conclusion"] == "feasible" and checked["objective"] == value and
            checked["reason"] == "enumeration_limit" and TASK.guarantee.amount == 2 and
            TASK.guarantee.bound.evaluate(dict(instance.parameters)) == lower,
            "/interpreter_exit", "inconsistent original problem")
    if window is not None:
        result["twice_window"] = value <= 2*window
    return dict(result, status="within_bound" if value <= 2*lower else "miss", makespan=value,
                lower=lower, job=job, machine=machine, point=point, actions=trace["actions"],
                interpreter_exit=checked, family="open")


def reconstruct_primary(fixtures):
    records, lemmas = [], []
    for name, data in fixtures.items():
        instance = MODEL.bind(data)
        controls = []
        for mode in ("full", "without_refinement", "without_retrieval"):
            control = transfer.window_control(data, instance.id, TASK.id, PROGRAMS["earliest"].id, mode)
            control["seconds"] = control["total_seconds"] = ELAPSED
            w = control["window"]
            jobs.check_window(data, w)
            if mode == "without_retrieval":
                require(w == controls[0]["window"], "/window", "control changed window")
                control["declaration"] = controls[0]["declaration"]
            else:
                control["declaration"] = f"windowBound{len(lemmas)}"
                lemmas.append((data, w))
            controls.append(control)
        lower = controls[0]["window"]["lower"]
        main = {k: execute(data, p, BUDGET, lower) for k, p in PROGRAMS.items()}
        extra = {}
        if any(v["status"] == "incomplete" for v in main.values()):
            extra = {k: execute(data, p, EXTRA, lower) for k, p in PROGRAMS.items()}
        records.append(dict(id=name, instance=instance.id, operations=data["count"],
                            primary=main, extended=extra, controls=controls))
    # Generate fresh Lean declarations from local data. Supplied proof text is compared as data.
    proof = dict(jobs.window_proof(lemmas), seconds=ELAPSED)
    triangle = dict(transfer.b03(), total_seconds=ELAPSED)
    for control in triangle["controls"]:
        control["seconds"] = ELAPSED
    return dict(schema="orproof.jsp-study.v1", manifest=MANIFEST, task=TASK.id,
                evidence="public_transfer", blind=False, algorithm_discovery=False,
                jobs=records, proof=proof, b03=triangle, seconds=ELAPSED,
                host=dict(system=ENVIRONMENT, processor=ENVIRONMENT, python=ENVIRONMENT,
                          randomization="none", peak_memory="unmeasured", interpreter_threads=1),
                provenance=dict(method="combine_rows@1", contract="agent", dispatch="agent",
                                data="SchedulingLab", capacity_lemma="agent", verification="lean_kernel"))


def reconstruct_repair(fixtures):
    trials = []
    for a, b, rev in dispatch_repair.candidates():
        attempt = execute(fixtures["dmu41"], rev.program)
        trials.append(dict(a=a, b=b, revision=rev.record(), run=attempt))
    require(tuple((r["a"], r["b"]) for r in trials) == GRID and
            len({r["run"]["program"] for r in trials}) == len(GRID),
            "/repair/trials", "incomplete search space")
    # Re-rank using only recomputed completions, original thresholds and interpreter counters.
    eligible = [r for r in trials if "makespan" in r["run"] and
                r["run"]["makespan"] <= 2*r["run"]["lower"]]
    eligible.sort(key=lambda r: (r["run"]["makespan"], r["run"]["counts"]["reads"], r["a"], r["b"]))
    require(eligible and eligible[0]["run"]["program"] == dispatch_repair.WINNER.id,
            "/repair/decision/selected", "archived program lost selection")
    winner = eligible[0]
    decision = dict(task=TASK.id, training="dmu41", programs=[r["run"]["program"] for r in trials],
                    metrics=["makespan", "reads", "a", "b"], selected=winner["run"]["program"],
                    traces=[r["run"]["trace"] for r in trials], budget=BUDGET)
    decision["id"] = identity("post-selection.v1", decision)
    retest = {name: execute(data, dispatch_repair.WINNER) for name, data in fixtures.items()}
    return dict(schema="orproof.jsp-repair.v1", primary="2e3fe0a", trials=trials, decision=decision,
                coefficients=[winner["a"], winner["b"]], retest=retest, scope="post_hoc_retest",
                held_out=False, family="open",
                authorship=dict(dispatch_skeleton="agent", grid="agent", choice="finite_search"))


def reconstruct():
    frozen = verify(expect=PIN)
    require(frozen["status"] == "unchanged", "/frozen", "core drift")
    jobs.check_predecessor(frozen)
    data = {row["id"]: jobs.read_fixture(row) for row in MANIFEST["instances"]}
    primary = reconstruct_primary(data)
    repair = reconstruct_repair(data)
    # No numerical references are supplied to either search or the interpreter.
    references = load(J/"references.json")
    for row in primary["jobs"]:
        row["reference_only"], = (ref for ref in references if ref["name"] == row["id"])
    require(verify(expect=PIN) == frozen, "/frozen", "source changed during replay")
    return frozen, primary, repair


def reconcile(rebuilt, primary, repair, access=None):
    frozen, main, tuned = rebuilt
    isolation = {}
    if access is not None:
        require(type(access) is dict and set(access) <= set(BARRIERS), "/access", "unknown phase")
    for role, raw, expected in (("primary", primary, main), ("repair", repair, tuned)):
        isolation[role] = access_status((access or {}).get(role), BARRIERS[role])
        check_inventory(raw.get("frozen"), frozen, role)
        compare({k: v for k,v in raw.items() if k != "frozen"}, expected, "/"+role)
    return summarize(main, tuned, isolation, frozen)


def summarize(main, tuned, isolation, frozen):
    attempts = []
    def add(phase, name, label, r):
        fact = {k: r[k] for k in ("instance", "program", "fuel", "status", "counts", "trace",
                                    "makespan", "lower", "diagnostic", "twice_window") if k in r}
        attempts.append(dict(fact, phase=phase, input=name, candidate=label))

    for row in main["jobs"]:
        for phase in ("primary", "extended"):
            for key, record in row[phase].items():
                add(phase, row["id"], key, record)
    for trial in tuned["trials"]:
        add("tuning", "dmu41", [trial["a"], trial["b"]], trial["run"])
    for name, run_ in tuned["retest"].items():
        add("retest", name, "budgeted", run_)

    def totals(phase, candidate=None):
        rows = [a for a in attempts if a["phase"] == phase and
                (candidate is None or a["candidate"] == candidate)]
        return dict(passed=sum(a["status"] == "within_bound" for a in rows), total=len(rows),
                    incomplete=sum(a["status"] == "incomplete" for a in rows))

    return dict(schema="orproof.jsp-replay.v1", status="recomputed", task=TASK.id,
                primary={k: totals("primary", k) for k in PROGRAMS}, extended=totals("extended"),
                tuning=totals("tuning"), retest=totals("retest"), attempts=attempts,
                decision=tuned["decision"], coefficients=tuned["coefficients"],
                access=isolation, source=frozen["current"], baseline=PIN,
                claims=dict(scope="public_instances", held_out=False, program_family="open",
                            windows=main["proof"]["digest"], interval_mapping="trusted",
                            b03=main["b03"]["controls"][0]["proof"]["target_sha256"],
                            host_and_timing="not_verified"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primary", type=Path, default=RECEIPTS/"jsp-report.json")
    parser.add_argument("--repair", type=Path, default=RECEIPTS/"jsp-repair.json")
    parser.add_argument("--access-log", type=Path)
    args = parser.parse_args()
    try:
        primary, p = read_report(args.primary)
        repair, r = read_report(args.repair)
        access, log = read_report(args.access_log) if args.access_log else (None, None)
        preflight(primary, repair, access)
        result = reconcile(reconstruct(), primary, repair, access)
        result["receipts"] = dict(primary=p, repair=r, access_log=log)
    except (ValueError, OSError, RecursionError, RuntimeError, AssertionError) as exc:
        print(json.dumps(dict(status="rejected", path=getattr(exc, "path", "/"), reason=str(exc))))
        return 1
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
