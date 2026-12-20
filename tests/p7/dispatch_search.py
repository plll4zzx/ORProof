"""Pre-register and select on public development cases only. No evaluation fixtures imported."""
import argparse
import json
from pathlib import Path
from time import perf_counter

from checks.freeze import verify
from core.analysis.linear import Branch, Row
from core.math import identity
from core.synthesis.methods import combine
from core.synthesis.patches import PATCH, Slot, Space
from frontends.program_text import parse
from tests.p7 import relocation
from tests.p7.dispatch_repair import SOURCE, WINNER
from tests.p7.evidence import compare, require
from tests.p7.jobs import MANIFEST, MODEL, PIN, PROGRAMS, TASK, check_predecessor, read_fixture
from tests.p7.jsp_replay import BUDGET, execute
from tests.p7.transfer import CATALOG

GROUPS = ("template", "open", "without_retrieval", "without_reuse")
# Pairs are the two duration weights before/after a generated branch.
FIXED = ((2, 2), (0, 0), (1, 1), (3, 3))
STRUCTURAL = ((2, 2), (0, 2), (2, 0), (1, 3))
# Next index in each of the six development strata; no score or reference filter.
EVALUATION = ("ta02", "ta42", "ta72", "dmu42", "dmu62", "dmu77")
POLICY = dict(task=TASK.id, development=[r["id"] for r in MANIFEST["instances"]],
              evaluation=list(EVALUATION), data_revision=MANIFEST["revision"],
              fuel=BUDGET, training_seconds_per_group=300, candidates_per_group=4,
              fixed=FIXED, structural=STRUCTURAL, groups=GROUPS,
              training_order=["all_six_within_bound", "sum_makespan", "sum_reads", "revision"],
              held_out_order=["passed", "paired_sum_makespan", "paired_sum_reads"],
              controls={**{k:p.id for k,p in PROGRAMS.items()}, "budgeted":WINNER.id},
              selection_data="public_development", actions="fixed", family="open")


def program_space():
    """Authorize only local preprocessing inside the scan. The host owns the choice and guard."""
    raw, _ = parse(SOURCE)
    scan = raw["body"][-2][4][0][2]
    choice, = scan
    require(choice[0] == "choose" and choice[4][1][2][:2] == ["*", 2],
            "/policy", "unexpected priority skeleton")
    choice[4][1][2][1] = "bias"
    scan.insert(0, Slot("policy", "statements", [["state", "bias", 2]],
                        ("t", "count"), ("state", "if", "update"), 4))
    return Space(TASK, raw)


def propose(space, early, late):
    body = [["state", "bias", early]]
    if late != early:
        body.append(["if", ["<=", "count", ["*", 2, "t"]], [["update", [["bias", late]]]], []])
    patch = dict(schema=PATCH, task=TASK.id, base=space.seed.id,
                 edits=[dict(op="fill", node="policy", body=body)])
    return space.apply(space.seed, patch, writable=("policy",))


def workload(data):
    n, m, p = data["jobs"], data["machines"], data["duration"]
    jobs = [sum(p[j*m:(j+1)*m]) for j in range(n)]
    machines = [0]*m
    for machine, duration in zip(data["device"], p):
        machines[machine] += duration
    return max(jobs), max(machines)


def bound_proof(data, retrieve):
    """Prove 2H >= 2B from the active workload row. No program facts in this cache."""
    instance = MODEL.bind(data)
    job, machine = workload(data)
    bound = max(job, machine)
    require(TASK.guarantee.amount == 2 and
            TASK.guarantee.bound.evaluate(dict(instance.parameters)) == bound,
            "/bound", "not the host workload threshold")
    origin = dict(task=TASK.id, instance=instance.id, premises=["job_order", "machine_exclusion"])
    rows = (Row.make("job", {"H":1}, -job, origin), Row.make("machine", {"H":1}, -machine, origin))
    target = Row.make("twice", {"H":2}, -2*bound, origin)
    branch = Branch("workload", ("H",), rows, target)
    model = identity("workload", branch.record())
    active = "job" if job >= machine else "machine"
    if retrieve:
        method = combine(CATALOG, TASK.id, instance.id, model, branch, [active])
        require(method["outcome"] == "proposed", "/bound/method", "no multiplier")
        witness = method["proposal"]
    else:
        witness = branch.propose(model, {active: 2})
    return dict(instance=instance.id, bound=bound, active=active, witness=witness,
                checked=branch.check(model, witness), mapping="trusted_workload_rows",
                generator="combine_rows@1" if retrieve else "direct_multiplier")


def measure(data, program, proof, *, mapping=None):
    result = execute(data, program, mapping=mapping)
    require(result["instance"] == proof["instance"], "/instance", "stale workload proof")
    if result["status"] != "incomplete":
        require(result["lower"] == proof["bound"] and
                (result["makespan"] <= 2*proof["bound"]) == (result["status"] == "within_bound"),
                "/bound", "wrong comparison")
    # Keep the schedule and actions; the exit duplicates the schedule.
    return {k:v for k,v in result.items() if k not in
            ("seconds", "total_seconds", "interpreter_exit", "replayed")}


def score(rows):
    feasible = all(r["status"] == "within_bound" for r in rows.values())
    return dict(eligible=bool(rows) and feasible, passed=sum(
        r["status"] == "within_bound" for r in rows.values()),
        makespan=sum(r["makespan"] for r in rows.values()) if feasible else None,
        reads=sum(r["counts"]["reads"] for r in rows.values()))


def choose(trials):
    ranked = sorted((t["score"]["makespan"], t["score"]["reads"], t["revision"]["id"])
                    for t in trials if t["score"]["eligible"])
    return ranked[0][2] if ranked else None


def search(group, fixtures, *, mapping=None):
    started = perf_counter()
    space = program_space()
    require(group in GROUPS and list(fixtures) == POLICY["development"], "/group", "unregistered split")
    trials, proofs, reused, curve = [], {}, 0, []
    proof_time = 0
    for pair in FIXED if group == "template" else STRUCTURAL:
        rev = propose(space, *pair)
        attempts = {}
        for name, data in fixtures.items():
            before = perf_counter()
            if name not in proofs or group == "without_reuse":
                proofs[name] = bound_proof(data, group != "without_retrieval")
            else:
                reused += 1
            proof_time += perf_counter()-before
            attempts[name] = measure(data, rev.program, proofs[name], mapping=mapping)
        trials.append(dict(parameters=pair, revision=rev.record(), attempts=attempts, score=score(attempts)))
        elapsed = perf_counter()-started
        curve.append(dict(seconds=elapsed, incumbent=choose(trials)))
        # A failed resource gate cannot produce a frozen winner.
        require(elapsed <= POLICY["training_seconds_per_group"], "/budget", "group over time")
    timings = dict(curve=curve, proof_seconds=proof_time, total_seconds=perf_counter()-started)
    return dict(group=group, trials=trials, proofs=proofs, reused=reused,
                selected=choose(trials)), timings


def train():
    before = verify(expect=PIN)
    require(before["status"] == "unchanged", "/source", "drift")
    check_predecessor(before)
    fixtures = {r["id"]: read_fixture(r) for r in MANIFEST["instances"]}
    groups, timings = {}, {}
    for group in GROUPS:
        groups[group], timings[group] = search(group, fixtures)
    require(verify(expect=PIN)["current"] == before["current"], "/source", "changed during selection")
    selection = dict(schema="orproof.jsp-selection.v1", policy=POLICY, groups=groups,
                     core=PIN, extensions=before["additions"])
    return dict(selection=selection, id=identity("jsp-selection", selection), timings=timings)


def verify_selection(receipt, expected_id):
    """Recompile each candidate, validate order, fold scores and check the externally pinned decision."""
    saved = receipt["selection"]
    require(identity("jsp-selection", saved) == expected_id == receipt["id"], "/id", "wrong selection")
    compare(saved["policy"], POLICY, "/policy")
    current = verify(expect=PIN)
    require(current["status"] == "unchanged" and saved["core"] in (PIN, relocation.PREVIOUS), "/source", "drift")
    for name, entry in saved["extensions"].items():
        relocation.check_extension(current, name, entry, saved["core"], "/extensions/")
    winners, space = {}, program_space()
    for group in GROUPS:
        data = saved["groups"][group]
        pairs = FIXED if group == "template" else STRUCTURAL
        compare([t["parameters"] for t in data["trials"]], pairs, "/parameters")
        for pair, trial in zip(pairs, data["trials"]):
            rev = propose(space, *pair)
            compare(trial["revision"], rev.record(), "/revision")
            require(set(trial["attempts"]) == set(POLICY["development"]), "/attempts", "missing input")
            compare(trial["score"], score(trial["attempts"]), "/score")
            if rev.id == data["selected"]:
                winners[group] = rev.program
        require(choose(data["trials"]) == data["selected"], "/selected", "wrong winner")
    return winners


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    report = train()
    with args.output.open("x", encoding="utf8", newline="\n") as stream:
        json.dump(report, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")
    print(report["id"])
