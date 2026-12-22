"""Generate and audit a Bellman proof from source JSON, a complete policy and its path."""
import json

from core.analysis.bellman import reconstruct
from core.math import identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import kernel


def render(raw, submitted, answer, scale, minimize):
    names = ["ORProof.Bellman." + d for d in
             ("Run.length", "Model.sound", "Model.suffixOptimal", "Model.correct")]
    data = REPORT.encode(answer, "/answers/0").decode()
    code = f"""import ORProof.Bellman
open ORProof.Bellman
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def graph := readStageModel {json.dumps(raw, ensure_ascii=False)} {scale}
def proposal := readCertificate {json.dumps(data, ensure_ascii=False)}
theorem directionAgrees : graph.minimize = {str(minimize).lower()} := by decide +kernel
theorem checked : graph.accept proposal = true := by decide +kernel
theorem allCells (k : Nat) (hk : k ≤ graph.stages.length) :
    ∃ r rs, proposal.rows.drop k = r :: rs ∧ ∀ s ∈ graph.states,
      graph.Optimal (graph.stages.drop k) s
        (recover (graph.stages.drop k) (proposal.rows.drop k) s) (value r s) :=
  graph.suffixOptimal (by
    have h := checked
    simp only [Model.accept, Bool.and_eq_true] at h
    exact h.1.1.2) k hk
theorem recoveredOptimum :
    graph.Optimal graph.stages graph.initial proposal.path (proposal.score graph) ∧
    proposal.path.length = graph.stages.length ∧ 0 < proposal.value.2 ∧
    proposal.value.1 * graph.scale = proposal.score graph * proposal.value.2 :=
  Model.correct checked
"""
    names.extend(["directionAgrees", "checked", "allCells", "recoveredOptimum"])
    if submitted is not None:
        code += f"""theorem boundSubmission :
    (proposal.path.map Edge.action, proposal.score graph) =
      readStageClaim {json.dumps(submitted, ensure_ascii=False)} {scale} := by decide +kernel
"""
        names.append("boundSubmission")
    code += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return code, names


def certify(raw, submitted, answers):
    scope = MODULE.parse(raw, "/task")
    candidate = MODULE.parse(submitted, "/candidate") if submitted is not None else None
    require(submitted is None or type(candidate) is dict, "E_TYPE", "/candidate", "object", "invalid")
    domain, scale = reconstruct(scope, candidate, answers)
    code, names = render(raw, submitted, answers[0], scale, domain.minimize)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Bellman")
    require(built.returncode == 0, "E_KERNEL", "/build", "compiled Bellman checker", "failed")
    status, axioms, _ = kernel.audited_module(kernel.ROOT, code, names)
    require(status == "accepted", "E_KERNEL", "/bellman", "complete Lean proof", status)
    return dict(toolchain=version, module=kernel.digest(code), axioms=axioms,
                task=identity(scope["schema"], scope), direction=scope["model"]["direction"],
                stages=len(domain.stages), states=len(domain.states),
                transitions=sum(len(e) for layer in domain.stages for e in layer.values()),
                conclusion="optimal_policy", scope="declared_finite_stage_graph",
                translation="host_and_lean_json", implementation_refinement="open",
                original_state_sufficiency="open")
