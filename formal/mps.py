"""Bind the raw MPS, reified problem, typed arithmetic and an optional feasible point."""
from core.math import Diagnostic, fields, identity
from core.mps import fingerprint, translate
from core.semantics import reify, require
from formal import kernel
from formal.semantics import _literal, _typed
import json


def generate(raw, ir, witness=None):
    compiled = json.dumps(reify(ir), separators=(",", ":"))
    module = f"""import ORProof.Mps
open ORProof ORProof.Semantics ORProof.Mps
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
def original : Task := readMps {_literal(raw.decode("ascii"))}
def projected : Task := readTask {_literal(compiled)}
def arithmetic : Typed := readTyped {_literal(_typed(ir))}
theorem wellFormed : valid original = true := by decide +kernel
theorem sameModel : original = projected := by decide +kernel
theorem sameTerms : arithmetic = syntaxOf original := by decide +kernel
theorem semantics (ρ : Env) :
    arithmetic.accepts ρ = safe original (assignment original.variables ρ) ∧
    arithmetic.objective.eval ρ = cost original (assignment original.variables ρ) :=
  correspondence original arithmetic sameTerms ρ
"""
    names = ["wellFormed", "sameModel", "sameTerms", "semantics", "ORProof.Semantics.correspondence"]
    if witness is not None:
        fields(witness, "/witness", ("point", "value"))
        point, value = witness["point"], witness["value"]
        require(type(point) is list and len(point) == len(ir.order) and all(type(x) is int for x in point)
                and type(value) is int, "/witness", "integer vector and integer cost", "invalid")
        module += f"""theorem feasibleCost : Possible original {point} ∧ cost original {point} = ({value} : Int) :=
  checked original _ _ wellFormed (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
        names += ["ORProof.Mps.bounded", "ORProof.Mps.checked", "feasibleCost"]
    return module+"".join(f"run_cmd ORProof.audit `{name}\n" for name in names), names


def certify(raw, *, candidate=None, witness=None, replay=None):
    ir = translate(raw, candidate)
    module, names = generate(raw, ir, witness)
    if witness is not None:
        answer = ir.instance.evaluate(dict(zip(ir.order, witness["point"])))
        require(answer.feasible and answer.objective == witness["value"], "/witness",
                "feasible point and exact cost", dict(feasible=answer.feasible, cost=answer.objective))
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Mps")
    if built.returncode:
        raise RuntimeError(built.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, module, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/declaration", "accepted", log[-1600:])
    view = reify(ir)
    rows = view["scenarios"][0]["rows"]
    libs = {n: kernel.digest((kernel.ROOT/"ORProof"/(n+".lean")).read_text(encoding="utf8"))
            for n in ("Mps", "Semantics", "Optimization", "Loop", "Transform", "Audit")}
    result = dict(schema="orproof.mps.receipt.v1", source=fingerprint(raw), ir=ir.id,
                  direction=view["direction"], constant=view["constant"], variables=len(ir.order),
                  rows=len(rows), nonzeros=sum(a != 0 for r in rows for a in r["coefficients"]),
                  problem=ir.instance.problem.id, witness=witness, toolchain=version,
                  module=kernel.digest(module), libraries=libs, axioms=axioms,
                  status="feasible_cost" if witness is not None else "correspondence",
                  trust=dict(input="host_bytes_and_lean_mps_elaborator", typed="python_reification",
                             semantics="lean_kernel", optimality="open", execution="open"))
    result["id"] = identity("mps.receipt", result)
    if replay is not None:
        require(identity("replay", replay) == identity("replay", result), "/replay",
                "regenerated receipt", "mismatch")
    return result
