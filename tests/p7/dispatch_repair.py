"""Post-selection experiment. Never replace the primary protocol or its failures."""
from itertools import product
import json

from core.math import identity
from core.program import lower
from core.synthesis.patches import PATCH, Slot, Space
from frontends.program_text import parse
from tests.p7.jobs import J, MANIFEST, MODEL, PIN, TASK, check_predecessor, execute, read_fixture, verify

SOURCE = (J/"budgeted.orp").read_text(encoding="utf8")
WINNER = lower(MODEL, parse(SOURCE)[0])
GRID = tuple(product((1, 2, 4, 8, 16, 32, 64, 128), (0, 1, 2, -1)))


def candidates():
    """Erase the archived preference before constructing any proposal."""
    raw, _ = parse(SOURCE)
    choice, = (b for b in WINNER.procedures[0].blocks if b.op == "choose")
    target = raw
    for key in choice.path.split("/")[1:]:
        target = target[int(key)] if isinstance(target, list) else target[key]
    reads = ("ready", "j", "free", "device", "machines", "pos", "duration", "done", "work")
    target[4] = Slot("priority", "expression", "j", reads, (), 0)
    space = Space(TASK, raw)
    i = ["+", ["*", "j", "machines"], ["at", "pos", "j"]]
    earliest = ["max", ["at", "ready", "j"], ["at", "free", ["at", "device", i]]]
    rest = ["-", ["at", "done", "j"], ["at", "work", "j"]]
    for a, b in GRID:
        score = ["+", ["+", ["*", a, earliest], ["*", b, ["at", "duration", i]]], rest]
        patch = dict(schema=PATCH, task=TASK.id, base=space.seed.id,
                     edits=[dict(op="fill", node="priority", expression=score)])
        yield a, b, space.apply(space.seed, patch, writable=("priority",))


def select(records):
    eligible = [v for v in records if v["run"]["status"] == "within_bound"]
    return min(eligible, key=lambda v: (v["run"]["makespan"], v["run"]["counts"]["reads"],
                                         v["a"], v["b"]), default=None)


def benchmark():
    frozen = verify(expect=PIN)
    if frozen["status"] != "unchanged":
        raise ValueError("core drift")
    check_predecessor(frozen)
    fixture, = (r for r in MANIFEST["instances"] if r["id"] == "dmu41")
    data = read_fixture(fixture)
    trials = []
    for a, b, revision in candidates():
        result = execute(data, revision.program)
        trials.append(dict(a=a, b=b, revision=revision.record(), run=result))
    winner = select(trials)
    if not winner or winner["revision"]["program"] != WINNER.id:
        raise AssertionError("archived source does not match the selected program")
    decision = dict(task=TASK.id, training=fixture["id"], programs=[t["revision"]["program"] for t in trials],
                    metrics=["makespan", "reads", "a", "b"], selected=WINNER.id,
                    traces=[t["run"]["trace"] for t in trials], budget=MANIFEST["fuel"])
    decision["id"] = identity("post-selection.v1", decision)
    retest = {r["id"]: execute(read_fixture(r), WINNER) for r in MANIFEST["instances"]}
    if verify(expect=PIN)["current"] != frozen["current"]:
        raise ValueError("changed source during retest")
    return dict(schema="orproof.jsp-repair.v1", primary="2e3fe0a", frozen=frozen, trials=trials,
                decision=decision, coefficients=[winner["a"], winner["b"]], retest=retest,
                scope="post_hoc_retest", held_out=False, family="open",
                authorship=dict(dispatch_skeleton="agent", grid="agent", choice="finite_search"))


if __name__ == "__main__":
    print(json.dumps(benchmark(), sort_keys=True, separators=(",", ":")))
