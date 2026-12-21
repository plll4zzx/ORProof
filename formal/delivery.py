"""Independently check allocation text, host scenarios, typed rows and actual decision."""
import json

from core.math import Diagnostic, identity
from core.revision import require
from formal import kernel, output_claims
from formal.semantics import _typed


def generate(binding, point, decision):
    # A Lean string literal is the only interface for documents. No model label
    # or user-provided fragment is spliced into a declaration as Lean syntax.
    def literal(text):
        return json.dumps(text, ensure_ascii=False)

    def vector(xs):
        require(type(xs) is list and all(type(x) is int for x in xs),
                "E_EVIDENCE", "/delivery/output", "integer vector", "malformed")
        return json.dumps(xs, separators=(",", ":"))

    names = ["ORProof.Delivery."+name for name in
             ("project", "restore", "sameCases", "exactProjection", "returned", "impossible")]
    names += ["rowsMatch", "orderMatches", "termsMatch", "termMeaning", "scenariosMatch",
              "originalDomain", "actualPoint", "originalExit"]
    body = f"""import ORProof.Delivery
open ORProof ORProof.Semantics ORProof.Delivery
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def originalData : Source := readDelivery {literal(binding.allocation_text)} {literal(binding.manifest_text)}
def submitted : Task := readTask {literal(binding.proposed.decode("ascii"))}
def expressions : Typed := readTyped {literal(_typed(binding.fixed))}
theorem rowsMatch : reconstruct originalData = submitted := by decide +kernel
theorem orderMatches : submitted.variables.map Variable.name =
    [{",".join(literal(k) for k in binding.fixed.order)}] := by decide +kernel
theorem termsMatch : expressions = syntaxOf submitted := by decide +kernel
theorem termMeaning (ρ : Env) :
    expressions.accepts ρ = safe submitted (assignment submitted.variables ρ) ∧
    expressions.objective.eval ρ = cost submitted (assignment submitted.variables ρ) :=
  correspondence submitted expressions termsMatch ρ
theorem scenariosMatch : agrees originalData submitted = true := by decide +kernel
theorem originalDomain (a : Schedule) :
    Common originalData a ↔ ∃ p, (problem submitted).feasible () p ∧ expand originalData p = a :=
  exactProjection originalData submitted rowsMatch scenariosMatch a
"""
    if point is None:
        require(decision is None, "E_EVIDENCE", "/delivery/output", "no schedule", "present")
        body += """theorem actualPoint : Impossible submitted :=
  empty submitted (by decide +kernel) (by decide +kernel)
theorem originalExit : ¬ ∃ a, Common originalData a :=
  impossible originalData submitted rowsMatch scenariosMatch actualPoint
"""
    else:
        require(type(point) is dict and set(point) == set(binding.fixed.order),
                "E_EVIDENCE", "/delivery/point", "exact order keys", "different")
        p = vector([point[k] for k in binding.fixed.order])
        output = vector(decision)
        body += f"""theorem actualPoint : Possible submitted {p} :=
  witness _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem originalExit : ∃ a, Common originalData a ∧ a.flatten = {output} :=
  returned originalData submitted rowsMatch scenariosMatch {p} actualPoint {output} (by decide +kernel)
"""
    return body + "".join(f"run_cmd ORProof.audit `{n}\n" for n in names), names


def certify(binding, point, decision):
    checks = output_claims.delivery(binding, point, decision)
    source, names = generate(binding, point, decision)
    source, names = checks.attach(source, names)
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT, "build", "ORProof.Delivery", "ORProof.Expected")
    if build.returncode:
        raise RuntimeError(build.stdout[-1200:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/delivery", "source equivalence and original exit", log[-1800:])
    libs = {k: kernel.digest((kernel.ROOT/"ORProof"/(k+".lean")).read_text(encoding="utf8"))
            for k in ("Delivery", "Semantics", "Optimization", "Transform", "Loop", "Audit", "Expected")}
    result = dict(schema="orproof.delivery-receipt.v1", module=kernel.digest(source),
                  libraries=libs, toolchain=version, axioms=axioms, binding=binding.id,
                  allocation=kernel.digest(binding.allocation_text), manifest=kernel.digest(binding.manifest_text),
                  submitted=kernel.digest(binding.proposed.decode("ascii")), ir=binding.fixed.id,
                  quantifier="exists_fixed_forall", status="proved",
                  conclusion="no_common_decision" if point is None else "common_witness",
                  point=point, decision=decision, domain="originalDomain", exit="originalExit",
                  trust=dict(source="host_text_and_lean_json_decoder", manifest="host_decoded",
                             typed_ir="python_reification", intent="external", runtime="open",
                             business_optimality="open", publication="withheld"))
    return dict(result, id=identity("orproof.delivery-receipt.v1", result))
