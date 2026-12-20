"""P7-03. Independent finite observations and two separately scoped Lean results."""
from fractions import Fraction
from itertools import product
import json

from checks.freeze import verify
from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, canonical, identity, load, scalar
from core.problem import declare
from core.program import explore, lower, replay, run
from core.search.relaxation import derive, verify_step
from formal import kernel, vector
from frontends.program_text import parse
from library.cover_research import problem as explicit_rows
from tests.cover_oracle import cost, covers, dual_paths, graphs
from tests.p7.unweighted import D, PIN, ROOT, bits, inputs

W = D.parent/"weighted"
MODEL = declare(load(W/"model.json"))
TASK = declare_analysis(declare_contract(MODEL, load(D/"twice.json")), load(W/"offline.json"))
SOURCE = (W/"dual.orp").read_text(encoding="utf8")
SPEC = parse(SOURCE)[0]
DUAL = lower(MODEL, SPEC)
ROUND = parse((ROOT/"examples/research/round.orp").read_text(encoding="utf8"))[0]
COMMON, RAISE, HALF = [ROOT/"library/p7"/(name+".lean") for name in ("Weighted", "Raise", "Round")]
LIB = [COMMON, RAISE]


def rational(value):
    return scalar("Rat", value, "/witness")


def specialize(primal):
    """Fill only the two declared holes of the frozen threshold program."""
    body = []
    for stmt in ROUND["body"]:
        if stmt[0] != "hole":
            body.append(stmt)
        elif stmt[1] == "threshold":
            body.append(["update", [["threshold", {"rat": [1, 2]}]]])
        elif stmt[1] == "primal":
            for i, v in enumerate(primal):
                body.append(["update", [[["at", "primal", i], canonical(v)]]])
        else:
            raise AssertionError(stmt)
    return lower(MODEL, dict(ROUND, body=body))


def threshold_run(instance, primal):
    if len(primal) != dict(instance.parameters)["n"]:
        raise ValueError("wrong primal dimension")
    program = specialize(primal)
    # The grid can reuse the computed point across all graphs and weights of
    # this size. Never reuse its exit verdict, cost, or an optimality claim.
    if program.read_sets()[program.procedures[0].name]["transitive"] != ["n"]:
        raise AssertionError("threshold point depends on more than dimension and witness")
    trace = run(program, TASK, instance)
    if replay(program, TASK, instance, trace) != trace:
        raise AssertionError("threshold replay")
    return trace


def triangle(witness):
    """Transfer the pre-freeze LP witness on this fixture only, with a pointwise comparison."""
    data = load(ROOT/"examples/research/triangle.json")
    n = len(data["weights"])
    instance = MODEL.bind(dict(inputs(n, data["edges"]), w=data["weights"]))
    expanded = explicit_rows(data)
    checked = 0
    for x in product((0, 1), repeat=n):
        left = instance.evaluate(dict(x=x))
        right = expanded.evaluate(dict(x=x))
        if (left.feasible, left.objective) != (right.feasible, right.objective):
            raise AssertionError(("LP correspondence", x))
        checked += 1
    transfer = verify_step(expanded, derive(expanded).step(witness)).record()
    if transfer["lp"]["status"] != "optimal":
        raise Diagnostic("E_OPTIMUM", "/witness", "equal primal and dual costs", transfer["lp"])
    if any(rational(t) != 0 for t in witness["dual"][len(data["edges"]):]):
        raise Diagnostic("E_WITNESS", "/dual", "edge prices only", witness["dual"])
    primal = [rational(v) for v in witness["primal"]]
    rounded = threshold_run(instance, primal)
    dual = run(DUAL, TASK, instance)
    for trace in (rounded, dual):
        if trace["status"] != "execution_checked" or trace["exit"]["contract"] != TASK.contract.id:
            raise AssertionError(trace)
    if rational(rounded["exit"]["objective"]) > 2*rational(transfer["bound"]):
        raise AssertionError("rounding loss")
    if replay(DUAL, TASK, instance, dual) != dual:
        raise AssertionError("dual replay")
    return dict(instance=instance.id, comparisons=checked, lp=transfer, witness=witness,
                round_run=rounded, dual_run=dual)


def round_grid():
    cache, count = {}, 0
    for n, edges in graphs(4):
        neutral = MODEL.bind(dict(inputs(n, ()), w=[0]*n))
        feasible = covers(n, edges)
        grid = []
        for x in product(range(3), repeat=n):
            if any(x[u]+x[v] < 2 for u, v in edges):
                continue
            if x not in cache:
                trace = threshold_run(neutral, [Fraction(v, 2) for v in x])
                if trace["status"] != "execution_checked":
                    raise AssertionError(trace)
                cache[x] = trace["output"]["point"]
            chosen = bits(cache[x])
            if chosen not in feasible or chosen != sum(1 << i for i, v in enumerate(x) if v >= 1):
                raise AssertionError((edges, x, chosen))
            grid.append((x, chosen))
        for weights in product((0, 1, 3), repeat=n):
            instance = MODEL.bind(dict(inputs(n, edges), w=weights))
            evaluated = {}
            for x, chosen in grid:
                if chosen not in evaluated:
                    evaluated[chosen] = instance.evaluate(cache[x])
                answer = evaluated[chosen]
                if (not answer.feasible or answer.objective != cost(weights, chosen)
                        or answer.objective > sum(w*t for w, t in zip(weights, x))):
                    raise AssertionError((instance.id, x, answer))
                count += 1
    return dict(checks=count, specialized_runs=len(cache), bound="twice_fractional_value",
                optimum="not_assumed", points=identity("threshold-grid", sorted(cache.items())))


def slot(name):
    procedure, = DUAL.procedures
    result, = (b.args[0] for b in procedure.blocks if b.op == "state" and
               SPEC["body"][int(b.path.split("/")[-1])][1] == name)
    return result


PRICE, RESIDUAL, SELECTED = map(slot, ("price", "residual", "selected"))


def check_path(trace, edges, weights, opt):
    """Recompute incident charges from prices rather than trusting residuals."""
    z = [0]*len(edges)
    residual = list(weights)
    chosen = [0]*len(weights)
    state = {PRICE: z, RESIDUAL: residual, SELECTED: chosen}
    actions, last_rank = [], len(weights)+1
    expected_prices = z.copy()
    expected_chosen = chosen.copy()
    for event in trace["trace"]:
        if event["op"] == "while":
            loads = [sum(y for edge, y in zip(edges, z) if i in edge) for i in range(len(weights))]
            if (z != expected_prices or chosen != expected_chosen or any(y < 0 for y in z)
                    or any(r < 0 or r+c != w or (x and r != 0)
                    for r, c, w, x in zip(residual, loads, weights, chosen))
                    or event["rank"] != len(weights)-sum(chosen) or event["rank"] >= last_rank):
                raise AssertionError(("invariant", actions, residual, z, chosen))
            last_rank = event["rank"]
        if event["op"] == "choose":
            expected = [e for e, (u,v) in enumerate(edges) if not chosen[u] and not chosen[v]]
            if event["allowed"] != expected or event["action"] not in expected:
                raise AssertionError(("choice", expected, event))
            actions.append(event["action"])
            u, v = edges[actions[-1]]
            delta = min(residual[u], residual[v])
            expected_prices[actions[-1]] += delta
            for i in (u, v):
                if residual[i] == delta:
                    expected_chosen[i] = 1
        for target, i, value in event.get("assignments", ()):
            state[target][i] = rational(value) if target != SELECTED else value
    point = trace["output"]["point"]
    if (actions != trace["actions"] or point["x"] != chosen or trace["status"] != "execution_checked"
            or not all(chosen[u] or chosen[v] for u, v in edges)
            or not cost(weights, bits(point)) == rational(trace["exit"]["objective"]) <= 2*sum(z) <= 2*opt
            or rational(trace["exit"]["goals"][0]["value"]) != opt):
        raise AssertionError(("certificate", trace["instance"], actions))
    return dict(actions=actions, x=chosen, prices=canonical(z), trace=identity("dual-trace", trace))


def compare(n, edges, weights):
    raw = dict(inputs(n, edges), w=canonical(weights))
    instance = MODEL.bind(raw)
    optimum = min(cost(weights, mask) for mask in covers(n, edges))
    count = dual_paths(edges, weights, optimum, [0]*len(edges))
    actual = explore(DUAL, TASK, instance)
    if actual["coverage"] != "complete" or actual["frontier"] or actual["status"] != "instance_checked":
        raise AssertionError((instance.id, actual["status"]))
    paths = [check_path(t, edges, weights, optimum) for t in actual["executions"]]
    if len(paths) != count or len({tuple(p["actions"]) for p in paths}) != count:
        raise AssertionError((raw, count, paths))
    return dict(inputs=raw, instance=instance.id, optimum=canonical(optimum), paths=paths)


def rounding_theorem():
    names = ["Half."+k for k in ("threshold", "lift", "rounded", "lpOptimal", "certified")]
    body, hashes, _ = vector._library([COMMON, HALF])
    source = vector.definitions(DUAL, TASK) + body + "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
    kernel.build(kernel.ROOT)
    status, axioms, log = kernel.check_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise AssertionError(log)
    return dict(status=status, source=source, digest=kernel.digest(source), library=hashes,
                theorem="Half.certified", axioms=axioms, problem=MODEL.id, contract=TASK.contract.id,
                premises=["fractional_feasible", "edge_prices_feasible", "equal_objectives"],
                open=["solver_termination", "certificate_availability", "fallback", "round_program_translation"],
                program_family="open")


def sweep():
    frozen = verify(expect=PIN)
    if frozen["status"] != "unchanged":
        raise ValueError("source drift")
    program = vector.verify(DUAL, TASK, LIB)
    if program["program_theorem"] != "proved":
        raise AssertionError(program.get("log", program["status"]))
    theorem = rounding_theorem()
    fixture = triangle(load(ROOT/"examples/research/routes.json")[0]["witness"])
    grid = round_grid()
    cases = [compare(n, edges, weights) for n, edges in graphs(4)
             for weights in product((0, 1, 3), repeat=n)]
    if verify(expect=PIN)["current"] != frozen["current"]:
        raise ValueError("source changed during weighted check")
    return dict(schema="orproof.p7-weighted.v1", frozen=frozen, problem=MODEL.id, task=TASK.id,
                contract=TASK.contract.id, dual=program, rounding=theorem, grid=grid, triangle=fixture,
                origin=dict(contract="design", methods="design", programs="agent_using_design",
                            proof_sources="agent", verification="lean_kernel", search="not_claimed"),
                instances=len(cases),
                paths=sum(len(c["paths"]) for c in cases), cases=cases)


if __name__ == "__main__":
    print(json.dumps(sweep(), sort_keys=True, separators=(",", ":")))
