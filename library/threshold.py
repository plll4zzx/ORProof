"""Open the typed comparison coefficients, derive local conditions, and rebind the guard."""
from dataclasses import replace
from fractions import Fraction

from core.analysis.linear import Row
from core.analysis.projection import Problem, project, UNSAVED
from core.math import Diagnostic, canonical, fields, identity, scalar
from formal.kernel import ROOT, digest
from .performance import analysis_model, generate
from .schedule_flow import schedule_flow
from .schedule_model import BOUND, threshold

SCHEMA = "orproof.threshold-derivation.v1"
ZERO = ("empty", "zero")


def _rat(x):
    return scalar("Rat", x, "/coefficient")


def specialize(program, t):
    """Change only the two checked Nat literals. Keep both successors and every other instruction."""
    main, *others = program.procedures
    flow = schedule_flow(program)
    # Edit the executable block. Edges in the analysis view may have been redirected.
    pc = flow.roles["compare"]
    block = main.blocks[pc]
    threshold(flow)
    t = _rat(t)
    if not 0 < t <= 1:
        raise Diagnostic("E_RANGE", block.path, "positive scan threshold at most one", canonical(t))
    guard = block.args[0]
    factors = []
    for term, v in zip(guard.args, (t.numerator, t.denominator)):
        literal, read = term.args
        factors.append(replace(term, args=(replace(literal, value=v), read)))
    new = replace(block, args=(replace(guard, args=tuple(factors)),))
    blocks = (*main.blocks[:pc], new, *main.blocks[pc+1:])
    return replace(program, procedures=(replace(main, blocks=blocks), *others))


def _closure(nodes, roots):
    needed = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in needed:
            continue
        if name not in nodes:
            raise Diagnostic("E_ORIGIN", "/goals", "named theorem", name)
        needed.add(name)
        todo.extend(nodes[name]["dependencies"])
    return {key: nodes[key]["id"] for key in sorted(needed)}


def _selection(program, flow):
    """Read which load comparisons follow from the actual choice guard and call contract."""
    dest, name, arguments, _ = flow["least"].args
    helper = next(p for p in program.procedures if p.name == name)
    machine, _, guard, _, _ = flow["choice"].args
    conclusions = []

    def visit(term):
        if term.op == "and":
            for child in term.args:
                visit(child)
        elif term.op == "<=" and term.args[0].value == "result":
            conclusions.append(term.args[1].value)

    for term in helper.ensures:
        visit(term)
    if guard.op != "==":
        raise Diagnostic("E_PREMISE", guard.path, "selected load equals call result", guard.key())
    read, answer = guard.args
    if (read.op != "at" or [arg.value for arg in read.args] != [flow.slot("load"), machine]
            or answer.value != dest):
        raise Diagnostic("E_PREMISE", guard.path, "load[machine] == best", guard.key())
    axes = []
    for (param, _), arg in zip(helper.params, arguments):
        if param in conclusions and arg.op == "at" and arg.args[0].value == read.args[0].value:
            axes.append(arg.args[1].value)
    if axes != [0, 1]:
        raise Diagnostic("E_PREMISE", flow["least"].path, "bounds for both machines", axes)
    return dict(guard=guard.id, axes=axes, postconditions=[t.id for t in helper.ensures])


def _normalize(row, model, nodes, obligations):
    # Positive B only. Dropping strict and nonhomogeneous rows weakens the premise.
    terms = dict(row.terms)
    intercept = terms.pop("base", Fraction(0))
    parameter = row.origin.get("parameter")
    if parameter:
        factor = parameter["factor"]
        if (parameter["guard"] != model.subject["guard"] or parameter["axis"] != "base"
                or intercept != factor*_rat(model.subject["threshold"])):
            raise Diagnostic("E_ORIGIN", "/parameter", "coefficient of the scan threshold", row.record())
        terms["t"], intercept = factor, Fraction(0)
    lemma = row.origin["lemma"]
    requirements = [lemma]
    if lemma in ("workOK", "firstOK"):
        requirements.extend(("permutationOK", "ledgerOK"))
    if lemma == "firstOK":
        requirements.extend(("monotoneOK", "scanOK"))
    if lemma == "referenceOK":
        requirements.append("permutationOK")
    blocks = {s["block"] for s in row.origin["origins"]}
    source = dict(row=row.record(), goals=_closure(nodes, requirements),
                  obligations=[g["id"] for g in obligations if g.get("block") in blocks])
    return Row.make(row.name, terms, intercept, source)


def premises(program, task, *, withdrawn=()):
    """Reconstruct each premise from a typed path and the variable's defining guard."""
    model = analysis_model(program, task)
    flow = schedule_flow(program)
    value = flow["bound"].args[1]
    if value.id != task.guarantee.bound.id:
        raise Diagnostic("E_PREMISE", value.path, "host comparison bound", value.id)
    selection = _selection(program, flow)
    graph, _ = generate(program, task)
    nodes = {n["name"]: n for n in graph["nodes"]}
    if any(type(k) is not str or k not in nodes for k in withdrawn):
        raise Diagnostic("E_ORIGIN", "/withdrawn", "known theorem names", list(withdrawn))
    revoked = set(withdrawn)
    obligations = [g for g in program.obligations(task) if g.get("procedure") == program.procedures[0].name]
    branches, missing = {}, []
    for branch in model.branches:
        if branch.name in ZERO:
            continue
        rows = []
        for r in branch.rows:
            if r.constant or r.origin["lemma"] == "Nat":
                continue
            row = _normalize(r, model, nodes, obligations)
            absent = sorted(revoked.intersection(row.origin["goals"]))
            if absent:
                missing.append(dict(branch=branch.name, row=row.name, goals=absent))
            else:
                rows.append(row)
        rows.append(Row.make("duration", dict(q=1), 0,
                             dict(type="Nat", problem=program.problem, variable="p")))
        branches[branch.name] = tuple(rows)
    files = ("../core/analysis/projection.py", "../library/threshold.py", "projection.py")
    sources = {f: digest((ROOT / f).read_text(encoding="utf8")) for f in files}
    scope = dict(model=model.id, program=program.id, task=task.id, analysis=program.bind(task).id,
                 target=task.target, guard=model.subject["guard"], block=flow.roles["compare"],
                 normalization="divide_by_positive_base", zero_branches=list(ZERO),
                 paths=model.subject["paths"], sources=sources, selection=selection,
                 transfer=_closure(nodes, ["checkedPerformance"]), withdrawn=sorted(revoked), missing=missing)
    return Problem(scope, "t", "z", ("a", "b", "q"), branches, (0, 1), task.guarantee.amount)


def _concrete(model, result, ratio, saved=UNSAVED):
    """Convert a projected proof into the integer CFG's original, unnormalized rows."""
    d, n = ratio.denominator, ratio.numerator
    bounds = {}
    t = _rat(result["parameter"])
    hash_id = model.id
    if saved is not UNSAVED:
        model.check(saved)
    for branch in model.branches:
        if branch.name in ZERO:
            weights = dict(base=n, zeroZ=d)
        else:
            line = result["selected"][branch.name]
            weights = {k: d*_rat(w) for k, w in line["multipliers"].items()}
            weights["base"] = n-d*(_rat(line["slope"])*t+_rat(line["intercept"]))
        if saved is UNSAVED:
            bounds[branch.name] = branch.propose(hash_id, weights)
        else:
            item = saved["bounds"][branch.name]
            expected = {row.name: canonical(weights.get(row.name, 0)) for row in branch.rows}
            if identity("weights", expected) != identity("weights", item["multipliers"]):
                raise Diagnostic("E_EVIDENCE", "/bounds/"+branch.name, "projected weights", "mismatch")
            bounds[branch.name] = item
    cert = dict(schema=BOUND, model=hash_id, bounds=bounds, refinements=[])
    model.check(cert)
    return cert


def proof_task(task, result):
    """Prove the sharper envelope value, retaining the host input domain and reference."""
    amount = _rat(result["minimum"])
    if not 1 <= amount <= task.guarantee.amount:
        raise Diagnostic("E_BOUND", "/minimum", "admissible strengthening", canonical(amount))
    guarantee = replace(task.guarantee, amount=amount)
    return replace(task, contract=replace(task.contract, guarantees=(guarantee,)))


def derive(program, task, saved=UNSAVED, *, withdrawn=(), limit=100000):
    problem = premises(program, task, withdrawn=withdrawn)
    if saved is not UNSAVED:
        fields(saved, "/derivation", ("schema", "scope", "projection", "candidate", "bounds"))
        if saved["schema"] != SCHEMA or saved["scope"] != problem.id:
            raise Diagnostic("E_SCOPE", "/derivation/scope", problem.id, saved["scope"])
    projection = project(problem, saved=UNSAVED if saved is UNSAVED else saved["projection"], limit=limit)
    result = projection["result"]
    candidate = bounds = None
    if result["fits"] and not problem.scope["withdrawn"] and _rat(result["parameter"]) > 0:
        candidate = specialize(program, result["parameter"])
        stronger = proof_task(task, result)
        bounds = _concrete(analysis_model(candidate, stronger), result, stronger.guarantee.amount,
                           UNSAVED if saved is UNSAVED else saved["bounds"])
    cert = dict(schema=SCHEMA, scope=problem.id, projection=projection,
                candidate=candidate.id if candidate else None, bounds=bounds)
    if saved is not UNSAVED and identity(SCHEMA, cert) != identity(SCHEMA, saved):
        raise Diagnostic("E_EVIDENCE", "/derivation", "reconstructed specialization and weights", "mismatch")
    return candidate, cert
