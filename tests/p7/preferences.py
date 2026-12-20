"""P7-02. Compare preferred executions only after auditing every legal action."""
from itertools import combinations
import json

from checks.freeze import verify
from core.math import identity, load
from core.program import replay, run
from core.synthesis.evaluation import rank
from core.synthesis.patches import PATCH, Slot, Space
from formal import vector
from frontends.program_text import parse
from tests.cover_oracle import covers, graphs, matching
from tests.p7.unweighted import D, LIB, MATCH, MODEL, PIN, TEXT, TWICE, bits, inputs


def choice(source):
    block, = (b for b in MATCH.procedures[0].blocks if b.op == "choose")
    for key in block.path.split("/")[1:]:
        source = source[int(key)] if isinstance(source, list) else source[key]
    return source


def candidates():
    source, _ = parse(TEXT)
    site = choice(source)
    site[4] = Slot("score", "expression", site[4], ("m", "left", "right", "selected", "edge"), (), 0)
    space = Space(TWICE, source)
    if space.seed.program.id != MATCH.id:
        raise AssertionError("changed baseline")
    yield "first", space.seed
    for name, score in load(D/"scores.json").items():
        raw, _ = parse(TEXT.replace("prefer edge", "prefer "+score))
        patch = dict(schema=PATCH, task=TWICE.id, base=space.seed.id,
                     edits=[dict(op="fill", node="score", expression=choice(raw)[4])])
        revised = space.apply(space.seed, patch, writable=("score",))
        if revised.source != raw:
            raise AssertionError("unexpected edit beyond preference")
        yield name, revised


def measure(program, n, edges):
    instance = MODEL.bind(inputs(n, edges))
    result = run(program, TWICE, instance)
    if result["status"] != "execution_checked" or replay(program, TWICE, instance, result) != result:
        raise AssertionError(result)
    path = tuple(result["actions"])
    used = bits(result["exit"]["point"])
    feasible = covers(n, edges)
    opt = min(bin(s).count("1") for s in feasible)
    value = result["exit"]["objective"]
    if (dict(matching(edges)).get(path) != used or used not in feasible
            or not opt <= value <= 2*opt or bin(used).count("1") != value):
        raise AssertionError((instance.id, path, used, value, opt))
    return dict(instance=instance.id, inputs=inputs(n, edges), actions=path, objective=value, optimum=opt,
                counts=result["counts"], trace=identity("trace", result))


def totals(rows):
    return dict(objective=sum(x["objective"] for x in rows),
                **{k: sum(x["counts"][k] for x in rows) for k in TWICE.computation.cost_units})


def select():
    policy = dict(comparison="lexicographic", metrics=["objective", "reads"])
    training = list(graphs(4))
    records, revisions, scores = {}, {}, {}
    for name, revision in candidates():
        program = revision.program
        proof = vector.verify(program, TWICE, LIB)
        if proof["program_theorem"] != "proved":
            raise AssertionError(proof.get("log", proof["status"]))
        runs = [measure(program, *case) for case in training]
        scores[name] = totals(runs)
        records[name] = dict(revision=revision.record(), proof=proof, trials=runs)
        revisions[name] = revision
    selected, order = rank(policy, MODEL.direction, scores)
    decision = dict(policy=policy, scores=scores, order=order, winner=selected[0],
                    programs={k: v.program.id for k, v in revisions.items()},
                    training=[row["instance"] for row in records["first"]["trials"]],
                    evidence=identity("preference-trials", records))
    decision["id"] = identity("preference-selection", decision)
    return decision, records, revisions[selected[0]].program


def evaluation_cases():
    # Fixed before comparing candidates. Six vertices are outside the 0..5 calibration.
    pairs = tuple(combinations(range(6), 2))
    for i in range(64):
        mask = (7919*i + 101) % (1 << len(pairs))
        yield 6, tuple(e for j, e in enumerate(pairs) if mask & (1 << j))


def study():
    before = verify(expect=PIN)
    if before["status"] != "unchanged":
        raise ValueError("source drift")
    decision, records, winner = select()
    base, selected = [], []
    for n, edges in evaluation_cases():
        base.append(measure(MATCH, n, edges))
        selected.append(measure(winner, n, edges))
    ids = {row["instance"] for row in selected}
    if len(ids) != len(selected) or ids.intersection(decision["training"]):
        raise ValueError("overlapping evaluation inputs")
    differences = [b["objective"]-a["objective"] for a, b in zip(base, selected)]
    evaluation = dict(selection=decision["id"], better=sum(x < 0 for x in differences),
                      equal=differences.count(0), worse=sum(x > 0 for x in differences),
                      baseline=totals(base), selected=totals(selected), trials=list(zip(base, selected)))
    if verify(expect=PIN)["current"] != before["current"]:
        raise ValueError("source changed during study")
    return dict(schema="orproof.p7-preferences.v1", frozen=before, decision=decision,
                candidates=records, evaluation=evaluation, general_dominance="open",
                comparison_scope="preferred_runs_only", proof_scope="all_allowed_actions")


if __name__ == "__main__":
    print(json.dumps(study(), sort_keys=True, separators=(",", ":")))
