"""Prove a reserve lower bound for every allocation of the selected requests."""
from core.math import Diagnostic, scalar
from .kernel import ROOT, audited_module, build, check_module, digest


def render(selection, *, direct=False):
    ctx = selection.context
    if ctx.select(selection.group) != selection:
        raise Diagnostic("E_SCOPE", "/selection", "recomputed neighborhood and totals", selection.id)
    routes = dict(ctx.eligible)
    demands, capacities = dict(ctx.requests), dict(ctx.regular)
    edges = [(i, j) for i in selection.group for j in routes[i]]
    if len(edges) > 512:
        raise Diagnostic("E_BUDGET", "/routes", 512, len(edges))

    def total(condition):
        return "(" + (" + ".join(f"x{k}" for k, edge in enumerate(edges) if condition(*edge)) or "0") + ")"

    def nat(n):
        return scalar("Nat", n, "/capacity")

    reg = total(lambda _, j: j in capacities)
    extra = total(lambda _, j: j not in capacities)
    lines = ["import ORProof.Audit", "import Std", ""]
    if not direct:
        lines.extend([
            "theorem reserveFloor (d c r e : Nat) (balance : d ≤ r + e) (cap : r ≤ c) :",
            "    d - c ≤ e := by omega", ""])
    lines.append("theorem checkedReserve")
    if edges:
        lines.append("    (" + " ".join(f"x{k}" for k in range(len(edges))) + " : Nat)")
    for h, k in enumerate(selection.group):
        quantity = total(lambda i, j: i == k)
        lines.append(f"    (delivery{h} : {quantity} = {nat(demands[k])})")
    for h, k in enumerate(selection.neighbors):
        if k in capacities:
            quantity = total(lambda i, j: j == k)
            lines.append(f"    (capacity{h} : {quantity} ≤ {nat(capacities[k])})")
    lines.append(f"    : {selection.floor} ≤ {extra} := by")
    if direct:
        # Independent path from the individual equations and capacity rows.
        lines.append("  omega")
    else:
        lines.extend([
            f"  have balance : {selection.demand} ≤ {reg} + {extra} := by omega",
            f"  have cap : {reg} ≤ {selection.regular} := by omega",
            f"  exact reserveFloor {selection.demand} {selection.regular} {reg} {extra} balance cap",
            "run_cmd ORProof.audit `reserveFloor"])
    lines.append("run_cmd ORProof.audit `checkedReserve")
    return "\n".join(lines) + "\n", edges


def verify(selection):
    source, edges = render(selection)
    version = build(ROOT)
    status, axioms, log = audited_module(ROOT, source, ("reserveFloor", "checkedReserve"), backend=check_module)
    return dict(status="kernel_checked" if status == "accepted" else status,
                subject=selection.context.subject, selection=selection.id, group=selection.group,
                resources=selection.neighbors, demand=selection.demand, regular=selection.regular,
                reserve_lower=selection.floor if status == "accepted" else None,
                conclusion="conditional_on_full_delivery", edge_variables=edges,
                encoding="trusted", target_source=source, target_sha256=digest(source),
                toolchain=version, axioms=axioms, log="" if status == "accepted" else log)
