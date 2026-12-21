"""Two independently replayable proof routes for one weighted vertex cover instance."""
from fractions import Fraction
from pathlib import Path

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, canonical, fields, identity, load, scalar
from core.math.linear import vector
from core.problem import declare
from core.program import lower as compile_program, run
from core.search.relaxation import derive, verify_step
from core.synthesis.research import Pending, Proposal, Research
from formal.relaxation import verify_ratio
from frontends.program_text import parse

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def problem(data):
    fields(data, "", ("weights", "edges"))
    w, edges = data["weights"], data["edges"]
    if type(w) is not list or type(edges) is not list:
        raise Diagnostic("E_TYPE", "/", "weights and edges arrays", "invalid")
    weights = vector(w, len(w), "/weights")
    if any(c < 0 for c in weights):
        raise Diagnostic("E_RANGE", "/weights", "nonnegative weights", w)
    seen = set()
    for i, e in enumerate(edges):
        if (type(e) is not list or len(e) != 2 or any(type(v) is not int or not 0 <= v < len(w) for v in e)
                or e[0] == e[1] or tuple(sorted(e)) in seen):
            raise Diagnostic("E_EDGE", f"/edges/{i}", "distinct simple edge", e)
        seen.add(tuple(sorted(e)))
    model = declare(dict(schema="orproof.problem.v1",
                         params=dict(n="Nat", m="Nat", w=["Vec", "n", "Rat"],
                                     left=["Vec", "m", "Nat"], right=["Vec", "m", "Nat"]),
                         decisions=dict(x=dict(type=["Vec", "n", "Nat"], domain=[0, 1])),
                         assumptions=[], direction="minimize",
                         constraints=[["<=", 1, ["+", ["at", "x", ["at", "left", i]],
                                                  ["at", "x", ["at", "right", i]]]] for i in range(len(edges))],
                         objective=["sum", "i", "n", ["*", ["at", "w", "i"], ["at", "x", "i"]]]))
    return model.bind(dict(n=len(w), m=len(edges), w=w, left=[u for u, v in edges], right=[v for u, v in edges]))


def _execute(instance, contract, route, spec, bindings):
    # Only checked numeric constants can be spliced at a declared hole.
    body = []
    for stmt in spec["body"]:
        if stmt[0] != "hole":
            body.append(stmt)
            continue
        name = stmt[1]
        values = bindings[name]
        if type(values) is list:
            body.extend(["update", [[["at", name, j], v]]] for j, v in enumerate(values))
        else:
            body.append(["update", [[name, values]]])
    program = compile_program(instance.problem, dict(spec, body=body))
    raw = load(EXAMPLES / "analysis/offline.json")
    raw["target"] = 1
    raw["computation"]["observations"] = {
        p.name: dict(when="start", granularity="whole", provenance="input") for p in instance.problem.params}
    task = declare_analysis(contract, raw)
    execution = run(program, task, instance, limit=256)
    # A large domain can exceed the optional exhaustive cross-check. The
    # actual interpreter output still needs a separate original Lean proof.
    if execution["status"] != "execution_checked" and execution.get("exit", {}).get("reason") != "enumeration_limit":
        if execution["status"] == "unknown":
            return Pending(execution)
        raise Diagnostic("E_EXECUTION", "/program", "completed run", execution.get("diagnostic", execution["status"]))
    result = dict(answer=execution["output"]["point"], execution=execution)
    if route == "dual":
        # Recover the auxiliary witness by the declared state, not a fixed slot number.
        paths = {f"/body/{i}" for i, stmt in enumerate(body) if stmt[:2] == ["state", "price"]}
        slots = [b.args[0] for b in program.procedures[0].blocks if b.path in paths]
        if len(slots) != 1:
            raise Diagnostic("E_WITNESS", "/price", "one edge price vector", len(slots))
        slot = slots[0]
        prices = [0] * len(bindings["order"])
        for event in execution["trace"]:
            for target, pos, value in event.get("assignments", []):
                if target == slot:
                    prices[pos] = value
        result["witness"] = dict(dual=prices + [0] * len(result["answer"]["x"]))
    return result


def _threshold(edits, _):
    # Coverage needs 2t <= 1 and charging needs factor*t >= 1.
    lo, hi = Fraction(1, edits["factor"]), Fraction(1, 2)
    if lo != hi:
        raise Diagnostic("E_THRESHOLD", "/threshold", "unique admissible threshold", canonical([lo, hi]))
    return dict(lower=canonical(lo), upper=canonical(hi), value=canonical(lo))


def _charges(x, costs, charges, bound):
    if any(a > b for a, b in zip(costs, charges)) or sum(charges) > bound:
        raise Diagnostic("E_CHARGE", "/lemma", "coordinate domination and total budget", x)
    return dict(selected=x, charges=canonical(charges), costs=canonical(costs),
                total=canonical(sum(costs, Fraction(0))), limit=canonical(bound))


def search(data, routes, *, budget=64, withdraw=(), origin="human", meter=None):
    instance = problem(data)
    weights = dict(instance.parameters)["w"]
    edges = tuple(map(tuple, data["edges"]))
    spec = dict(schema="orproof.contract.v1", scope="instance", actions="all", stop="solution", steps=None,
                guarantees=[dict(kind="feasible"), dict(kind="ratio", amount=2, reference="optimum")])
    contract = declare_contract(instance.problem, spec, [instance])
    factor = spec["guarantees"][1]["amount"]
    task = dict(problem=instance.problem.id, instance=instance.id, contract=contract.id, specification=spec,
                input=dict(weights=canonical(weights), edges=canonical(edges)), origin="human")
    graph = Research(task)
    scope = dict(scope="instance", instance=instance.id)
    templates = {}

    def goal(name, statement, kind, env):
        graph.goal(name, statement, environment=env, assumptions=["weights >= 0", "simple graph"],
                   scope=scope, allow=[kind])

    def add(name, parent, kind, edits, deps, rule, check, source="host", cost=1):
        graph.register(Proposal(name, parent, kind, edits, deps, rule, source, cost, check))

    goal("original", spec["guarantees"], "provide_proof", scope)
    goal("domain", "nonnegative vertex costs", "provide_proof", scope)
    add("weights", "domain", "provide_proof", {}, (), "bind_original",
        lambda e, d: dict(weights=canonical(weights)))

    def transform(edit, deps):
        if edit["model"] != "box_lp":
            raise Diagnostic("E_TRANSFORM", "/model", "box_lp", edit["model"])
        lp = derive(instance)
        return dict(id=lp.id, mapping=lp.mapping)

    def lower(edit, deps):
        model = derive(instance)
        if "model" in edit:
            mapping = deps[edit["model"]]
            if mapping["id"] != model.id:
                raise Diagnostic("E_MAPPING", "/lp", model.id, mapping["id"])
            w = dict(dual=edit["dual"])
        else:
            w = deps[edit["run"]]["witness"]
        transfer = verify_step(instance, model.step(w))
        return dict(witness=w, transfer=transfer.record())

    def optimum(edit, deps):
        w = dict(deps[edit["bound"]]["witness"], primal=edit["primal"])
        transfer = verify_step(instance, derive(instance).step(w))
        status = transfer.checked.record()["status"]
        if status != "optimal":
            raise Diagnostic("E_OPTIMUM", "/witness", "equal feasible primal and dual values",
                             status)
        return dict(witness=w, transfer=transfer.record())

    def rounded(edit, deps):
        value = deps["threshold"]["value"]
        t = value if edit["threshold"] == "derive" else edit["threshold"]
        if scalar("Rat", t, "/threshold") != scalar("Rat", value, "/derived"):
            raise Diagnostic("E_THRESHOLD", "/threshold", value, t)
        primal = vector(deps[edit["optimum"]]["witness"]["primal"], len(weights), "/primal")
        return _execute(instance, contract, "round", templates["round"], dict(primal=canonical(primal), threshold=value))

    def dual(edit, deps):
        order = edit["order"]
        if (type(order) is not list or any(type(i) is not int for i in order)
                or sorted(order) != list(range(len(edges)))):
            raise Diagnostic("E_ORDER", "/order", "edge permutation", order)
        return _execute(instance, contract, "dual", templates["dual"], dict(order=order))

    def charge(edit, deps):
        row = deps[edit["bound"]]
        checked = verify_step(instance, derive(instance).step(row["witness"])).checked
        x = deps[edit["run"]]["answer"]["x"]
        costs = [a * b for a, b in zip(x, weights)]
        if edit["route"] == "round" and edit["lemma"] == "coordinate_charge":
            charges = [factor * a * b for a, b in zip(checked.primal, weights)]
        elif edit["route"] == "dual" and edit["lemma"] == "tight_endpoints":
            charges = [a * (b - slack) for a, b, slack in zip(x, weights, checked.slack)]
        else:
            raise Diagnostic("E_LEMMA", "/lemma", "applicable lemma", edit["lemma"])
        return _charges(x, costs, charges, factor * checked.lower)

    def apply(edit, deps):
        candidate = deps[edit["run"]]["answer"]
        facts = deps[edit["lemma"]]
        result = instance.evaluate(candidate)
        if (facts["selected"] != candidate["x"] or not result.feasible
                or facts["total"] != canonical(result.objective)):
            raise Diagnostic("E_APPLY", "/answer", "covered and same objective", candidate)
        return dict(answer=candidate, cost=canonical(result.objective))

    def original(edit, deps):
        candidate = deps[edit["recovery"]]
        step = derive(instance).step(deps[edit["bound"]]["witness"])
        proof = verify_ratio(instance, step, candidate["answer"], factor)
        if proof["status"] != "kernel_ratio_checked":
            return Pending(proof)
        return dict(**candidate, route=edit["route"], contract=contract.id, kernel=proof)

    if type(routes) is not list:
        raise Diagnostic("E_TYPE", "/routes", "array", type(routes).__name__)
    goal("threshold", "admissible rounding interval", "change_abstraction", scope)
    add("derive_threshold", "threshold", "change_abstraction", dict(factor=factor),
        ("domain",), "coverage_and_cost", _threshold)
    for i, route in enumerate(routes):
        path = f"/routes/{i}"
        if type(route) is not dict or route.get("route") not in ("round", "dual"):
            raise Diagnostic("E_ROUTE", path, "round or dual", route)
        r = route["route"]
        if r not in templates:
            templates[r], _ = parse((EXAMPLES / "research" / (r + ".orp")).read_text(encoding="utf8"))
        template = identity("program.template", templates[r])
        key = f"{r}.{i}"
        run, bound, lemma, recovery = (key + "." + s for s in ("run", "bound", "lemma", "recovery"))
        env = dict(candidate=key, route=r)
        goal(run, "construct candidate", "change_program", env)
        goal(bound, "dual lower bound", "provide_proof", env)
        goal(lemma, "sum of selected weights <= twice certified lower bound", "propose_lemma", env)
        goal(recovery, "apply charges to recovered original feasible point", "provide_proof", env)
        certificate = bound
        if r == "round":
            fields(route, path, ("route", "model", "threshold", "lemma", "witness"))
            witness = route["witness"]
            fields(witness, path + "/witness", ("primal", "dual"))
            lp = key + ".model"
            goal(lp, "affine relaxation and transfer map", "change_model", env)
            add(lp, lp, "change_model", dict(model=route["model"]),
                ("domain",), "derive_affine", transform, origin)
            opt = key + ".optimal"
            goal(opt, "LP optimum with primal witness", "provide_proof", env)
            add(bound, bound, "provide_proof", dict(model=lp, dual=witness["dual"]),
                (lp,), "check_lp", lower, origin)
            add(opt, opt, "provide_proof", dict(bound=bound, primal=witness["primal"]),
                (bound,), "primal_dual_equality", optimum, origin)
            add(run, run, "change_program", dict(template=template, threshold=route["threshold"], optimum=opt),
                (opt, "threshold"), "threshold_rounding", rounded, origin)
            certificate = opt
        else:
            fields(route, path, ("route", "order", "lemma"))
            add(run, run, "change_program", dict(template=template, order=route["order"]), ("domain",),
                "raise_min_residual", dual, origin)
            add(bound, bound, "provide_proof", dict(run=run), (run,), "check_edge_dual", lower)
        add(lemma, lemma, "propose_lemma", dict(lemma=route["lemma"], route=r, bound=certificate, run=run),
            (run, certificate), "sum_charges", charge, origin)
        add(recovery, recovery, "provide_proof", dict(run=run, lemma=lemma),
            (lemma, run), "check_applicability", apply)
        premises = (bound, recovery, certificate) if certificate != bound else (bound, recovery)
        add(key, "original", "provide_proof", dict(route=r, recovery=recovery, bound=certificate),
            premises, "lean_original_ratio", original, cost=1 if r == "round" else 2)
    return graph.run("original", budget, withdraw, meter=meter)
