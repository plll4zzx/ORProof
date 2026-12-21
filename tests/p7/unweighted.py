"""Compare actual ORProof executions to the pre-freeze bit-set oracle."""
from hashlib import sha256
from pathlib import Path
import json

from checks.freeze import verify
from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, identity, load
from core.problem import declare
from core.program import explore, lower, replay, run
from formal import kernel, loops, vector
from frontends.program_text import parse
from tests.cover_oracle import covers, graphs, matching

PIN = "8fc86f2a80cec292d906c716425b59136573e2cfd4fe4eb2639d8a2acb51c931"
ROOT = Path(__file__).resolve().parents[2]
D = ROOT/"examples/p7/cover"
LIB = [ROOT/"library"/"p7"/name for name in ("Matching.lean", "Link.lean")]
MODEL = declare(load(D/"model.json"))
OFFLINE = load(D/"offline.json")
EXACT = declare_analysis(declare_contract(MODEL, load(ROOT/"examples/contracts/family_optimal.json")), OFFLINE)
TWICE = declare_analysis(declare_contract(MODEL, load(D/"twice.json")), OFFLINE)


def compile_source(text):
    return lower(MODEL, parse(text)[0])


SEARCH = compile_source((D/"exact.orp").read_text(encoding="utf8"))
TEXT = (D/"matching.orp").read_text(encoding="utf8")
MATCH = compile_source(TEXT)


def inputs(n, edges):
    return dict(n=n, m=len(edges), left=[u for u, v in edges], right=[v for u, v in edges])


def bits(point):
    return sum(value << i for i, value in enumerate(point["x"]))


def compare(n, edges):
    raw = inputs(n, edges)
    instance = MODEL.bind(raw)
    feasible = set(covers(n, edges))
    opt = min(bin(mask).count("1") for mask in feasible)
    for mask in range(1 << n):
        row = instance.evaluate(dict(x=[(mask >> i) & 1 for i in range(n)]))
        if row.feasible != (mask in feasible) or row.objective != bin(mask).count("1"):
            raise AssertionError(("model", raw, mask, row))

    exact = run(SEARCH, EXACT, instance, limit=1)
    if exact["status"] != "execution_checked":
        raise AssertionError(("exact", raw, exact.get("diagnostic")))
    exit_ = exact["exit"]
    if (exit_["coverage"] != "box_cover" or exit_["frontier_size"] != 0 or
            exit_["bounds"] != dict(lower=opt, upper=opt) or exit_["objective"] != opt or
            bits(exit_["point"]) not in feasible or exit_["conclusion"] != "optimal"):
        raise AssertionError(("optimality", raw, opt, exit_))

    expected = dict(matching(edges))
    actual = explore(MATCH, TWICE, instance)
    if actual["status"] != "instance_checked" or actual["coverage"] != "complete" or actual["frontier"]:
        raise AssertionError(("coverage", raw, actual["status"], actual["frontier"]))
    seen, paths = set(), []
    for run_ in actual["executions"]:
        path = tuple(run_["actions"])
        result = bits(run_["exit"]["point"])
        value = run_["exit"]["objective"]
        if (path in seen or expected.get(path) != result or result not in feasible
                or value != bin(result).count("1") or not opt <= value <= 2*opt
                or run_["exit"]["goals"][0]["value"] != opt or run_["family"] != "open"):
            raise AssertionError(("path", raw, path, expected.get(path), result, opt, value))
        seen.add(path)
        paths.append(dict(actions=path, selected=result, size=value, trace=identity("trace", run_)))
    if seen != expected.keys():
        raise AssertionError(("missing", raw, expected.keys()-seen))
    return dict(inputs=raw, instance=instance.id, optimum=opt, exact=identity("trace", exact),
                assignments=1 << n, paths=paths)


def theorem():
    """Audit the standalone theorem and separately check the program-specific goals."""
    source = LIB[0].read_text(encoding="utf8")
    names = ["Matching."+x for x in ("gain", "keep", "enabled", "rules", "allChoices")]
    toolchain = kernel.build(kernel.ROOT)
    status, axioms, log = kernel.check_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise AssertionError(log)
    try:
        loops.generate(MATCH, TWICE)
    except Diagnostic as exc:
        if exc.code != "E_ENCODING":
            raise
        blocked = exc.record()
    else:
        raise AssertionError("revisit the scalar adapter restriction")
    program = vector.verify(MATCH, TWICE, LIB)
    if program["program_theorem"] != "proved":
        raise AssertionError(program.get("log", program["status"]))
    return dict(status=status, subject="Matching.machine", result="Matching.guarantee",
                theorem="Matching.allChoices", toolchain=toolchain, axioms=axioms,
                source=source, digest=kernel.digest(source), scalar_diagnostic=blocked, program=program,
                program_translation=program["trust"]["translation"],
                implementation_refinement=program["trust"]["implementation_refinement"])


def sweep():
    before = verify(expect=PIN)
    if before["status"] != "unchanged":
        raise ValueError("source drift")
    rows = [compare(n, edges) for n, edges in graphs(5)]
    sample = MODEL.bind(load(D/"path.json"))
    runs = []
    for program, task in ((SEARCH, EXACT), (MATCH, TWICE)):
        trace = run(program, task, sample)
        if replay(program, task, sample, json.loads(json.dumps(trace))) != trace:
            raise AssertionError("failed path replay")
        runs.append(trace)
    proof = theorem()
    if verify(expect=PIN)["current"] != before["current"]:
        raise ValueError("source changed during sweep")
    return dict(schema="orproof.p7-unweighted.v2", scope="all_labelled_simple_graphs_through_five",
                frozen=before, model=MODEL.id, search=SEARCH.bind(EXACT).id, matching=MATCH.bind(TWICE).id,
                programs={p.name: sha256(p.read_bytes()).hexdigest() for p in D.glob("*.orp")},
                graphs=len(rows), assignments=sum(row["assignments"] for row in rows),
                paths=sum(len(row["paths"]) for row in rows),
                strategy_sensitive=sum(len({p["size"] for p in row["paths"]}) > 1 for row in rows),
                cases=rows, replays=runs, mathematics=proof,
                family=dict(matching=proof["program"]["program_theorem"], exact="open"))


if __name__ == "__main__":
    print(json.dumps(sweep(), sort_keys=True, separators=(",", ":")))
