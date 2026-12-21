"""Kernel review of the encoded transshipment, independent of the optimizer's verdict."""
from core.math import Diagnostic
from formal import kernel, output_claims

RULES = ["ORProof.Repair."+n for n in ("weakDual", "minimumRepair", "shortage")]


def literals(entries):
    def integer(n):
        if type(n) is not int:
            raise Diagnostic("E_TYPE", "/certificate", "integer", "invalid")
        return str(n) if n >= 0 else f"({n})"
    return "["+",".join("⟨"+",".join(map(integer, row))+"⟩" for row in entries)+"]"


def render(network, fees, report):
    if len(fees) != len(network.arcs):
        raise Diagnostic("E_COST", "/fees", "all arcs", "missing")
    proof, result = report["evidence"], report["result"]
    cut = proof["kind"] == "cut"
    prices = [-int(i in proof["cut"]) for i in range(len(network.supply))] if cut else proof["potential"]
    if len(prices) != len(network.supply):
        raise Diagnostic("E_SHAPE", "/potential", "all nodes", "missing")
    nodes = literals((i, b, prices[i]) for i, b in enumerate(network.supply))
    arcs = literals((a.tail, a.head, a.lower, a.upper, a.cost, f) for a, f in zip(network.arcs, fees))
    code = f"""import ORProof.Repair
open ORProof.Repair
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def rows : List Node := {nodes}
def edges : List Arc := {arcs}
"""
    if cut:
        deficit = result["shortage"]
        if type(deficit) is not int or deficit <= 0:
            raise Diagnostic("E_CUT", "/shortage", "positive shortage", "invalid")
        code += f"""theorem deficit : dual (fun _ => 0) rows edges = {deficit} := by decide +kernel
theorem noPlan : ∀ xs, feasible rows edges xs ≠ true :=
  shortage (by rw [deficit]; decide +kernel)
"""
        names = [*RULES, "deficit", "noPlan"]
    else:
        xs = proof["flow"]
        if not all(type(v) is int and v >= 0 for v in (*xs, result["priority"], result["secondary"], report["weight"])):
            raise Diagnostic("E_TYPE", "/flow", "natural values", "invalid")
        code += f"""def solution : List Int := {list(xs)}
theorem minimumPlan : best rows edges solution :=
  minimumRepair (by decide +kernel) (by decide +kernel)
theorem scores : total Arc.fee edges solution = {result["priority"]} ∧
    total Arc.base edges solution = {result["secondary"]} ∧ weight edges = {report["weight"]} :=
  by decide +kernel
"""
        names = [*RULES, "minimumPlan", "scores"]
    return code+"".join(f"run_cmd ORProof.audit `{n}\n" for n in names), names


def check(network, fees, report):
    checks = output_claims.repair(network, fees, report)
    code, names = render(network, fees, report)
    code, names = checks.attach(code, names)
    version = kernel.lake(kernel.ROOT, "env", "lean", "--version")
    version.check_returncode()
    pin = (kernel.ROOT/"lean-toolchain").read_text().strip().split(":v")[-1]
    if not version.stdout.startswith(f"Lean (version {pin},"):
        raise Diagnostic("E_VERSION", "/toolchain", pin, "mismatch")
    kernel.lake(kernel.ROOT, "build", "ORProof.Repair", "ORProof.Expected").check_returncode()
    status, axioms, _ = kernel.audited_module(kernel.ROOT, code, names)
    if status != "accepted":
        raise Diagnostic("E_PROOF", "/repair", "accepted", status)
    return dict(module=kernel.digest(code), axioms=axioms, status="kernel_checked",
                scope="encoded_network", translation="open",
                theory=kernel.digest((kernel.ROOT/"ORProof/Repair.lean").read_text(encoding="utf8")),
                libraries={k:kernel.digest((kernel.ROOT/"ORProof"/(k+".lean")).read_text(encoding="utf8"))
                           for k in ("Audit", "Expected")},
                toolchain=version.stdout.strip())
