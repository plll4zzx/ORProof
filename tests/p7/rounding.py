"""P7-03: connect a certified LP point to the original weighted-cover contract."""
import argparse
import json
from math import lcm
from pathlib import Path
from subprocess import TimeoutExpired
import sys

from checks.freeze import verify
from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import canonical, identity, load
from core.math.linear import check
from core.problem import declare
from core.program import lower, replay, run
from core.search.relaxation import derive, verify_step
from formal import kernel, vector
from formal.relaxation import verify_ratio
from frontends.program_text import parse
from tests.p7.evidence import compare, require
from tests.p7.lp_pair import proposal
from tests.p7.unweighted import inputs, ROOT, PIN
from tests.p7.weighted import COMMON, DUAL, HALF, LIB, MODEL, PRICE, TASK, explicit_rows, rational

R = ROOT/"examples/p7/rounding"
PROBLEM = declare(load(R/"model.json"))
CONTRACT = declare_contract(PROBLEM, load(ROOT/"examples/contracts/family_optimal.json"))
ANALYSIS = declare_analysis(CONTRACT, load(R/"offline.json"))
SOURCE = (R/"round.orp").read_text(encoding="utf8")
ROUND = lower(PROBLEM, parse(SOURCE)[0])
COORDINATES = COMMON.parent/"Coordinates.lean"
RECOVER = COMMON.parent/"Recover.lean"
TRIANGLE = ROOT/"examples/research/triangle.json"


def relaxation(data):
    """Check column and row correspondence against the original symbolic graph."""
    explicit = explicit_rows(data)
    edges, weights = data["edges"], data["weights"]
    n, m = len(weights), len(edges)
    original = MODEL.bind(dict(inputs(n, edges), w=weights))
    model = derive(explicit)
    lp = model.lp
    require(model.sign == 1 and model.box == ((0, 1),)*n and lp.offset == 0 and len(lp.matrix) == m+n and
            lp.costs == tuple(map(rational, weights)) and lp.rhs == (1,)*m+(-1,)*n,
            "/mapping", "wrong cost, box, direction or rhs")
    for i, row in enumerate(lp.matrix):
        expected = tuple(int(j in edges[i]) if i < m else -int(i-m == j) for j in range(n))
        require(row == expected, f"/matrix/{i}", "wrong incidence row")
    return original, explicit, model


def edge_prices(data, dual):
    """Eliminate upper-box multipliers by removing excess charge, then recheck the result."""
    edges = data["edges"]
    z = list(dual[:len(edges)])
    for i, weight in enumerate(data["weights"]):
        incident = [j for j, e in enumerate(edges) if i in e]
        excess = sum(z[j] for j in incident)-rational(weight)
        for j in incident:
            if excess <= 0:
                break
            drop = min(z[j], excess)
            z[j] -= drop
            excess -= drop
    return z


def prepare(data, witness):
    original, explicit, model = relaxation(data)
    record = dict(instance=original.id, explicit=explicit.id, mapping=model.mapping,
                  task=TASK.id, problem=MODEL.id, contract=TASK.contract.id,
                  witness=witness, program=ROUND.id, rounding_task=ANALYSIS.id)
    if witness is None:
        return original, dict(record, obstruction="missing_witness"), None, None
    checked = check(model.lp, witness)
    record["lp"] = checked.record()
    if checked.dual is not None:
        record["transfer"] = verify_step(explicit, model.step(witness)).record()
    if checked.primal is None:
        return original, dict(record, obstruction="missing_primal"), None, None
    prices = None
    if checked.dual is None:
        record["obstruction"] = "missing_dual"
    elif checked.upper != checked.lower:
        record["obstruction"] = "positive_gap"
    else:
        prices = edge_prices(data, checked.dual)
        normalized = dict(primal=witness["primal"], dual=canonical(prices)+[0]*len(checked.primal))
        verified = verify_step(explicit, model.step(normalized))
        require(verified.checked.upper == verified.checked.lower == checked.upper,
                "/dual", "normalization changed LP optimum")
        record.update(edge_prices=canonical(prices), normalized=verified.record())
    return original, record, checked.primal, prices


def scaled(values, denominator):
    result = [v*denominator for v in values]
    require(all(v.denominator == 1 for v in result), "/scale", "not a common denominator")
    return [int(v) for v in result]


def coordinate_input(primal):
    d = lcm(1, *(x.denominator for x in primal))
    return dict(n=len(primal), den=d, q=scaled(primal, d))


def family_source(program=ROUND):
    """Place independent generated goals in separate namespaces, preserving both definitions."""
    graph, target = vector.generate(program, ANALYSIS, [COORDINATES])
    original = vector.definitions(DUAL, TASK)
    header = "import ORProof.Indexed\nimport ORProof.Audit\n"
    require(original.startswith(header) and target.startswith(header), "/imports", "unexpected preamble")
    base, libraries, _ = vector._library([COMMON, HALF])
    bridge, loc, _ = vector._library([RECOVER])
    source = (header+"namespace Original\n"+original[len(header):]+base+"\nend Original\n"
              +target[len(header):]+bridge)
    roots = ["Original.Half.lift", "Original.Half.lpOptimal", "Coordinates.unique",
             "Recover.fractional", "Recover.certified", "Recover.observed"]
    names = [node["name"] for node in graph["nodes"]]+roots
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in roots)
    scope = dict(rule="p7-coordinate-transfer.v1", task=TASK.id, original=kernel.digest(original),
                 graph=graph, library={**libraries, **loc}, family_source=kernel.digest(source))
    return scope, source, names


def literal(values, kind="Nat"):
    require(kind in ("Nat", "Int") and all(type(x) is int and x >= 0 for x in values),
            "/encoding", "expected nonnegative integer numerators")
    return f"(fun i => ({values} : List {kind})[i]?.getD 0)"


def concrete(data, point, coords, prices):
    """Only validated integers are inserted in the host's theorem template."""
    edges = data["edges"]
    weights = tuple(map(rational, data["weights"]))
    unit = lcm(1, *(v.denominator for v in (*weights, *(prices or []))))
    amounts = scaled(weights, unit)
    w = literal(amounts, "Int")
    require(len(point["x"]) == len(amounts), "/observed", "incomplete decision")
    cost = sum(v*c for v,c in zip(point["x"], amounts))
    left, right = (literal([e[i] for e in edges]) for i in range(2))
    names = ["Observed.dataOK", "Observed.primalOK", "Observed.pointOK", "Observed.costOK",
             "Observed.fractional"]
    source = f"""
namespace Observed
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def p : Original.VectorGoal.Inputs := ⟨{len(edges)}, {len(weights)}, {left}, {right}, {w}, {unit}⟩
def q : ORProof.Indexed.Vec := {literal(coords["q"])}
def d : Nat := {coords["den"]}
def x : ORProof.Indexed.Vec := {literal(point["x"])}
theorem dataOK : Original.VectorGoal.validInput p := by
  unfold Original.VectorGoal.validInput
  decide
theorem primalOK : Original.Half.relaxed p (Recover.num q) d := by
  unfold Original.Half.relaxed
  decide
theorem pointOK : VectorGoal.feasible (Recover.input p q d) x := by
  unfold VectorGoal.feasible
  decide
theorem costOK : Original.VectorGoal.cost p x = {cost} := by decide
theorem fractional : Original.VectorGoal.feasible p x ∧
    Original.VectorGoal.cost p x * d ≤ Original.Weighted.value p (Recover.num q) * 2 := by
  have a := Recover.observed p q d dataOK x pointOK primalOK
  exact ⟨a.1, a.2.1⟩
"""
    if prices is not None:
        names.extend(["Observed.dualOK", "Observed.equality", "Observed.solution", "Observed.allRuns"])
        source += f"""
def z : Original.Weighted.QVec := {literal(scaled(prices, unit), "Int")}
theorem dualOK : Original.Weighted.dual p z := by
  unfold Original.Weighted.dual
  decide
theorem equality : Original.Weighted.value p (Recover.num q) =
    Original.VectorGoal.sumI p.i0 z * d := by decide
theorem solution : Original.VectorGoal.post p x :=
  (Recover.observed p q d dataOK x pointOK primalOK).2.2 z dualOK equality
theorem allRuns : Recover.runs p q d (Original.VectorGoal.post p) :=
  (Recover.certified p q d z dataOK primalOK dualOK equality).2.2
"""
    source += "end Observed\n"+"".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return source, names, unit, cost


def certify(data, point, coords, prices, program=ROUND):
    scope, family, names = family_source(program)
    ground, goals, unit, cost = concrete(data, point, coords, prices)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Indexed")
    if built.returncode:
        raise RuntimeError(built.stdout)
    status, axioms, log = kernel.check_module(kernel.ROOT, family+ground, names+goals)
    require(status == "accepted", "/lean", status+": "+log[:1800])
    return dict(scope=scope, toolchain=version, axioms=axioms, unit=unit, cost_numerator=cost,
                source=family+ground, target=kernel.digest(family+ground),
                roots=goals, loop_heads=coords["n"]+1, status=status)


def fallback_route(data, original):
    proof = vector.verify(DUAL, TASK, LIB)
    require(proof["program_theorem"] == "proved", "/fallback/proof", "unproved fallback")
    trace = run(DUAL, TASK, original, limit=1)
    require(replay(DUAL, TASK, original, trace, limit=1) == trace and "output" in trace,
            "/fallback/trace", "incomplete fallback")
    answer = trace["output"]["point"]
    result = original.evaluate(answer)
    require(result.feasible, "/fallback/point", "infeasible fallback")
    prices = [0]*len(data["edges"])
    for event in trace["trace"]:
        for slot, index, value in event.get("assignments", ()):
            if slot == PRICE:
                prices[index] = value
    explicit = explicit_rows(data)
    step = derive(explicit).step(dict(dual=prices+[0]*len(data["weights"])))
    certificate = verify_ratio(explicit, step, answer, 2)
    require(certificate["status"] == "kernel_ratio_checked", "/fallback/solution", "unproved exit")
    return dict(program=DUAL.id, proof=proof, execution=trace, edge_prices=prices,
                point=answer, cost=canonical(result.objective), certificate=certificate)


def route(data, witness=None, *, fallback=False):
    frozen = verify(expect=PIN)
    require(frozen["status"] == "unchanged", "/source", "core drift")
    original, report, primal, prices = prepare(data, witness)
    report.update(schema="orproof.p7-rounding.v1", frozen=PIN, data=data, fallback_requested=fallback,
                  original_ratio="open", rounding_ratio="open", route="open",
                  trust=dict(source_to_lean="trusted", python_to_lean="open",
                             solver_termination="open", certificate_availability="open"))
    if primal is not None:
        coords = coordinate_input(primal)
        bound = PROBLEM.bind(coords)
        execution = run(ROUND, ANALYSIS, bound, limit=1)
        require(replay(ROUND, ANALYSIS, bound, execution, limit=1) == execution and
                "output" in execution, "/execution", "incomplete coordinate execution")
        point = execution["output"]["point"]
        evaluated = original.evaluate(point)
        require(evaluated.feasible and point["x"] == [int(2*v >= 1) for v in primal],
                "/point", "invalid original solution or coordinate mismatch")
        proof = certify(data, point, coords, prices)
        require(evaluated.objective*proof["unit"] == proof["cost_numerator"],
                "/cost", "original cost disagrees with checked output")
        report.update(coordinates=coords, execution=execution, point=point, cost=canonical(evaluated.objective),
                      proof=proof, route="fractional", fractional_bound="proved")
        if prices is not None:
            report.update(original_ratio="proved", rounding_ratio="proved", route="round")
    if fallback and report["original_ratio"] == "open":
        report["fallback"] = fallback_route(data, original)
        report.update(route="primal_dual", original_ratio="proved")
    if report["original_ratio"] == "proved":
        chosen = report["fallback"] if report["route"] == "primal_dual" else report
        report["solution"] = dict(route=report["route"], point=chosen["point"], cost=chosen["cost"])
    require(verify(expect=PIN)["current"] == frozen["current"], "/source", "changed during run")
    return json.loads(json.dumps(report, allow_nan=False))


def recheck(data, witness, saved, *, fallback=False):
    # Only host inputs select the task, program, fallback policy and reviewed Lean code.
    expected = route(data, witness, fallback=fallback)
    compare(saved, expected, "/report")
    return expected


def read_proposal(data, candidate):
    # Never copy a solver verdict, command or helper path into the mathematical receipt.
    original, _, model = relaxation(data)
    require(type(candidate) is dict and candidate.get("schema") == "orproof.lp-pair.v1" and
            candidate.get("model") == identity("lp", model.lp.record()) and
            candidate.get("original") == original.id and "witness" in candidate,
            "/proposal", "unrelated or malformed proposal")
    return candidate["witness"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=TRIANGLE)
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--witness", type=Path)
    sources.add_argument("--solve", type=Path, help="save a new LP candidate file and verify it")
    sources.add_argument("--proposal", type=Path, help="verify an archived candidate without Z3")
    parser.add_argument("--timeout-ms", type=int, default=10000)
    parser.add_argument("--fallback", action="store_true")
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    if args.solve and args.replay:
        parser.error("use --proposal for offline replay")
    try:
        data = load(args.data)
        witness = load(args.witness) if args.witness else None
        if args.solve:
            original, _, model = relaxation(data)
            candidate = dict(proposal(model.lp, args.timeout_ms), original=original.id)
            with args.solve.open("x", encoding="utf8", newline="\n") as stream:
                json.dump(candidate, stream, sort_keys=True, separators=(",", ":"))
                stream.write("\n")
            witness = read_proposal(data, candidate)
        elif args.proposal:
            witness = read_proposal(data, load(args.proposal))
        if args.replay:
            report = recheck(data, witness, load(args.replay), fallback=args.fallback)
        else:
            report = route(data, witness, fallback=args.fallback)
        print(json.dumps(report, sort_keys=True, separators=(",", ":")))
        return int(report["original_ratio"] == "open")
    except (TimeoutExpired, RuntimeError, OSError) as exc:
        print(json.dumps(dict(status="unknown", reason=str(exc))))
        return 1
    except ValueError as exc:
        print(json.dumps(dict(status="rejected", reason=str(exc))))
        return 2


if __name__ == "__main__":
    sys.exit(main())
