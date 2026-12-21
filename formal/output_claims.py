"""Obligations derived from host schedules and checked network certificates."""
import json

from core.math import Diagnostic, identity
from core.semantics import read
from formal.expected import Expectations, _affine, _coords, literal


def delivery(binding, point, decision):
    checks = Expectations()
    checks.require("Delivery", "project", "restore", "sameCases", "exactProjection", "returned", "impossible")
    task = read(binding.expected)
    order = [v["name"] for v in task["variables"]]
    checks.data("originalData", "Source", "readDelivery "+literal(binding.allocation_text)+" "+
                literal(binding.manifest_text))
    checks.data("submitted", "Task", "readTask "+literal(binding.expected.decode("ascii")))
    checks.data("expressions", "Typed", "readTyped "+literal(_affine(task)))
    checks.theorem("rowsMatch", "reconstruct originalData = submitted")
    checks.theorem("orderMatches", "submitted.variables.map Variable.name = "+json.dumps(order))
    checks.theorem("termsMatch", "expressions = syntaxOf submitted")
    checks.theorem("termMeaning", """∀ ρ : Env,
        expressions.accepts ρ = safe submitted (assignment submitted.variables ρ) ∧
        expressions.objective.eval ρ = cost submitted (assignment submitted.variables ρ)""")
    checks.theorem("scenariosMatch", "agrees originalData submitted = true")
    checks.theorem("originalDomain", """∀ a : Schedule,
        Common originalData a ↔ ∃ p, (problem submitted).feasible () p ∧ expand originalData p = a""")
    if point is None:
        if decision is not None:
            raise Diagnostic("E_EVIDENCE", "/delivery/output", "no decision", "present")
        checks.theorem("actualPoint", "Impossible submitted")
        checks.theorem("originalExit", "¬ ∃ a, Common originalData a")
    else:
        if type(point) is not dict or set(point) != set(order):
            raise Diagnostic("E_EVIDENCE", "/delivery/point", "all source orders", "different")
        checks.theorem("actualPoint", "Possible submitted "+_coords([point[k] for k in order]))
        checks.theorem("originalExit", "∃ a, Common originalData a ∧ a.flatten = "+_coords(decision))
    return checks


def repair(network, fees, report):
    from library.flow_priority import assess

    # Replay the submitted evidence. Never ask a solver to replace a missing certificate.
    if type(report) is not dict or type(report.get("evidence")) is not dict:
        raise Diagnostic("E_EVIDENCE", "/repair", "submitted certificate", "missing")
    fresh = assess(network, fees, evidence=report["evidence"])
    if identity("repair-assessment", fresh) != identity("repair-assessment", report):
        raise Diagnostic("E_PROOF", "/repair", "matching network and scores", "different")
    result, proof = fresh["result"], fresh["evidence"]
    checks = Expectations()
    checks.require("Repair", "weakDual", "minimumRepair", "shortage")
    cut = result["status"] == "infeasible"
    prices = ([-1 if i in result["cut"] else 0 for i in range(len(network.supply))]
              if cut else proof["potential"])
    rows = [f"Node.mk {i} ({amount}) ({prices[i]})" for i, amount in enumerate(network.supply)]
    edges = [f"Arc.mk {e.tail} {e.head} {e.lower} {e.upper} {e.cost} {fees[i]}"
             for i, e in enumerate(network.arcs)]
    checks.data("rows", "List Node", "["+",".join(rows)+"]")
    checks.data("edges", "List Arc", "["+",".join(edges)+"]")
    if cut:
        checks.theorem("deficit", f'dual (fun _ => 0) rows edges = {result["shortage"]}')
        checks.theorem("noPlan", "∀ xs, feasible rows edges xs ≠ true")
    else:
        checks.data("solution", "List Int", _coords(list(proof["flow"])))
        checks.theorem("minimumPlan", "best rows edges solution")
        checks.theorem("scores", f"""total Arc.fee edges solution = {result["priority"]} ∧
            total Arc.base edges solution = {result["secondary"]} ∧ weight edges = {fresh["weight"]}""")
    return checks
