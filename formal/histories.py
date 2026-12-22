"""Rebuild history keys, all competing policies, and ordered objective values in Lean."""
import json

from core.analysis.histories import reconstruct
from core.math import identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import kernel

DECLARATIONS = ["Model.causal", "Model.released", "legal_table", "tabulate", "Model.coverage",
                "Model.attainable", "Model.sound"]


def literal(text):
    return json.dumps(text, ensure_ascii=False)


def render(raw, submitted, keys, rows, count, request, aggregation):
    names = ["ORProof.Histories." + s for s in DECLARATIONS]
    code = f"""import ORProof.Histories
open ORProof.Histories
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sourceModel := readHistories {literal(raw)}
def answers := readAnswers {literal(REPORT.encode(rows, '/answers').decode())}
theorem keysAgree : sourceModel.keys = readKeys {literal(REPORT.encode(keys, '/keys').decode())} :=
  by decide +kernel
theorem policyCount : (tables sourceModel.keys).length = {count} := by decide +kernel
theorem validMass : sourceModel.valid = true := by decide +kernel
theorem quantifiers : sourceModel.expected = {str(aggregation == "expectation").lower()} ∧
    sourceModel.complete = {str(request != "efficient_point").lower()} ∧
    decide (sourceModel.goals.length = 1) = {str(request == "optimum").lower()} := by decide +kernel
theorem verified : sourceModel.check answers = true := by decide +kernel
theorem allAnswers : ∀ a ∈ answers, sourceModel.Correct a := Model.sound verified
"""
    names.extend(["keysAgree", "policyCount", "validMass", "quantifiers", "verified", "allAnswers"])
    if submitted is not None:
        code += f"""theorem boundSubmission : answers.map Answer.outcomes =
    readSubmitted {literal(submitted)} := by decide +kernel
"""
        names.append("boundSubmission")
    if request == "optimum":
        code += """theorem scalarOptimal (a : Answer) (ha : a ∈ answers) (π : Policy)
    (h : sourceModel.Legal π) : weak (sourceModel.loss a) (sourceModel.score π) = true :=
  (allAnswers a ha).optimal (of_decide_eq_true quantifiers.2.2) π h
"""
        names.append("scalarOptimal")
    if request == "complete_front":
        code += """theorem allValues (v : Score) :
    (∃ a ∈ answers, sourceModel.loss a = v) ↔
      (∃ π, sourceModel.Legal π ∧ sourceModel.score π = v) ∧ sourceModel.Efficient v :=
  Model.frontier verified quantifiers.2.1 v
"""
        names.extend(["ORProof.Histories.Model.frontier", "allValues"])
    code += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return code, names


def certify(raw, submitted, rows):
    scope = MODULE.parse(raw, "/task")
    candidate = MODULE.parse(submitted, "/candidate") if submitted is not None else None
    require(submitted is None or type(candidate) is dict, "E_TYPE", "/candidate", "object", "invalid")
    domain, keys = reconstruct(scope, candidate, rows)
    request = scope["model"]["request"]
    code, names = render(raw, submitted, keys, rows, domain.size, request, scope["model"]["aggregation"])
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Histories")
    require(built.returncode == 0, "E_KERNEL", "/build", "compiled histories", "failed")
    status, axioms, _ = kernel.audited_module(kernel.ROOT, code, names)
    require(status == "accepted", "E_KERNEL", "/histories", "complete Lean proof", status)
    return dict(toolchain=version, module=kernel.digest(code), axioms=axioms, keys=keys, policies=domain.size,
                information=domain.groups, request=request, aggregation=scope["model"]["aggregation"],
                conclusion=request, scope="listed_deterministic_policies",
                task=identity(scope["schema"], scope), action_timing="irrevocable_visible_prefix",
                translation="host_and_lean_json", implementation_refinement="open",
                competitive_ratio="open", general_distribution="open")
