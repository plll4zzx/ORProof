"""P7-04. Apply the same frozen row combination method to two public problems."""
from itertools import combinations
from time import perf_counter

from core.analysis.linear import Branch, Row
from core.knowledge import Catalog
from core.math import Diagnostic, identity, load
from core.search.relaxation import derive
from core.synthesis.methods import combine
from formal.relaxation import verify_ratio
from tests.p7.unweighted import ROOT
from tests.p7 import weighted

CATALOG = Catalog(load(ROOT/"library/methods.json"))
MODES = ("full", "without_refinement", "without_retrieval")
BUDGET = 32


def search(task, revision, model, branch, supports, mode):
    """Try unit multipliers as a fixed control, or retrieve a candidate and replay it."""
    if mode not in MODES:
        raise ValueError("unknown method control")
    start = perf_counter()
    trials = []
    for support in supports:
        if len(trials) == BUDGET or (mode == "without_refinement" and trials):
            break
        if mode == "without_retrieval":
            proposal = branch.propose(model, dict.fromkeys(support, 1))
            trial = dict(rule="unit_weights", support=support, proposal=proposal)
        else:
            trial = combine(CATALOG, task, revision, model, branch, support)
            proposal = trial["proposal"]
        trials.append(trial)
        if proposal is None:
            continue
        try:
            checked = branch.check(model, proposal)
        except Diagnostic as err:
            if mode != "without_retrieval" or err.code != "E_COMBINATION":
                raise
            trial.update(outcome="rejected", diagnostic=err.record())
            continue
        if mode != "without_retrieval":
            combine(CATALOG, task, revision, model, branch, support, replay=proposal)
        return dict(mode=mode, budget=BUDGET, outcome="checked", trials=trials, checked=checked,
                    seconds=perf_counter()-start)
    return dict(mode=mode, budget=BUDGET, outcome="open", trials=trials, seconds=perf_counter()-start)


def b03():
    # Only the primal coordinates are supplied. Do not read the known dual or objective.
    fixture = weighted.explicit_rows(load(ROOT/"examples/research/triangle.json"))
    model = derive(fixture)
    lp = model.lp
    primal = load(ROOT/"examples/research/routes.json")[0]["witness"]["primal"]
    z = sum(weighted.rational(x)*c for x,c in zip(primal, lp.costs)) + lp.offset
    axes = tuple("x"+str(i) for i in range(len(lp.costs)))
    rows = tuple(Row.make("r"+str(i), dict(zip(axes, a)), -b, origin)
                 for i, (a,b,origin) in enumerate(zip(lp.matrix, lp.rhs, model.mapping["rows"])))
    goal = Row.make("gap", dict(zip(axes, lp.costs)), lp.offset-z, dict(model=model.id, point=primal))
    branch = Branch("lp", axes, rows, goal)
    names = tuple(r.name for r in rows)
    supports = [names] + [s for k in range(1, len(axes)+1) for s in combinations(names, k)]
    revision = weighted.specialize([weighted.rational(v) for v in primal]).id
    records = []
    for mode in MODES:
        record = search(weighted.TASK.id, revision, model.id, branch, supports, mode)
        records.append(record)
        if record["outcome"] != "checked":
            continue
        proposal = record["trials"][-1]["proposal"]
        witness = dict(primal=primal, dual=[proposal["multipliers"][r.name] for r in rows])
        trace = weighted.triangle(witness)
        point = trace["round_run"]["output"]["point"]
        proof = verify_ratio(fixture, model.step(witness), point, 2)
        if proof["status"] != "kernel_ratio_checked":
            raise AssertionError(proof.get("log", proof["status"]))
        record.update(proof=proof, transfer=trace)
    return dict(scope="public_triangle_reproduction", original=weighted.MODEL.id,
                explicit_instance=fixture.id, program=revision, analysis=model.mapping, controls=records)


def window(data, refine):
    """Enumerate proof premises, without modifying either dispatch policy."""
    queues = [[] for _ in range(data["machines"])]
    p = data["duration"]
    for j in range(data["jobs"]):
        first = j*len(queues)
        end = first+len(queues)
        for i in range(first, end):
            queues[data["device"][i]].append((i, sum(p[first:i]), sum(p[i+1:end])))
    best, trials = None, 0
    for m, rows in enumerate(queues):
        for a in sorted({0, *(r for _,r,_ in rows)} if refine else {0}):
            ordered = sorted((t, i) for i,r,t in rows if r >= a)
            total = sum(p[i] for _, i in ordered)
            for k, (t,i) in enumerate(ordered):
                b = t if refine else 0
                value = a+total+b
                trials += 1
                if not best or value > best["lower"]:
                    best = dict(lower=value, machine=m, release=a, tail=b, load=total,
                                indices=sorted(i for _,i in ordered[k:]))
                if not refine:
                    break
                total -= p[i]
    return dict(best, trials=trials)


def window_control(data, instance, task, revision, mode):
    start = perf_counter()
    w = window(data, mode != "without_refinement")
    origin = dict(instance=instance, window=w, dependencies=["precedence", "Window.capacity"])
    branch = Branch("window", ("start", "end", "horizon"), (
        Row.make("release", {"start":1}, -w["release"], origin),
        Row.make("load", {"end":1, "start":-1}, -w["load"], origin),
        Row.make("tail", {"horizon":1, "end":-1}, -w["tail"], origin)),
        Row.make("bound", {"horizon":1}, -w["lower"], origin))
    analysis = identity("window", origin)
    record = search(task, revision, analysis, branch, [("release","load","tail")], mode)
    return dict(record, window=w, analysis=analysis, total_seconds=perf_counter()-start)
