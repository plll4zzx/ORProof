"""Bind capacity-prefix policy conclusions to the original allocation and task declaration."""
from core.analysis.timing import SCHEMA
from core.math import Diagnostic
from core.revision import require
from core.wire import REPORT
from formal import kernel
from formal.expected import Expectations, literal

DECLARATIONS = ("choices_exact", "distinct_box", "distinct", "common_exact", "necessary",
                "chosen", "exists_policy", "before", "after", "earliest_exact", "later", "blocked")


def obligations(binding, summary, submitted):
    """Construct the host's required inputs and types before generating any proof."""
    checks = Expectations()
    checks.require("Timing", *DECLARATIONS)
    checks.data("sourceData", "Source", "readDelivery "+literal(binding.allocation_text)+" "+
                literal(binding.manifest_text))
    checks.data("records", "List Profile", "readProfiles "+
                literal(REPORT.encode(summary["profiles"], "/profiles").decode()))
    checks.theorem("profilesExact", "[0,1,2].map (profile sourceData) = records")
    checks.theorem("noDuplicates", "∀ k u, (choices sourceData k u).Nodup")
    checks.theorem("possibleExactly", "∀ k, possible sourceData k = true ↔ ∃ π, Works sourceData k π")
    checks.theorem("actualBefore", "possible sourceData 0 = true ↔ ∃ a, Common sourceData a")
    checks.theorem("fullRevelation", """possible sourceData 2 = true ↔
        ∀ c ∈ sourceData.scenarios, ∃ a, Fits sourceData a c""")
    count, k = summary["common"], summary["earliest"]
    checks.theorem("commonCount", f"(choices sourceData 0 []).length = {count}")
    checks.theorem("firstStage", "Earliest sourceData "+("none" if k is None else f"(some {k})"))
    if count == 1:
        checks.require("Timing", "unique_common")
        checks.theorem("uniqueSchedule", "∃ a, Common sourceData a ∧ ∀ b, Common sourceData b → b = a")
    if count == 0 and k is not None:
        checks.require("Timing", "separation")
        checks.theorem("strictGap", """(¬∃ a, Common sourceData a) ∧
            ∀ c ∈ sourceData.scenarios, ∃ a, Fits sourceData a c""")
    if submitted is not None:
        checks.require("Timing", "submitted")
        checks.data("proposal", "Submission", "readSubmission "+literal(submitted))
        checks.theorem("policyBound", f"""proposal.schema = {literal(SCHEMA)} ∧
            proposal.binding = {literal(binding.id)} ∧ proposal.stage ≤ 2 ∧ outputs sourceData proposal = proposal.allocations ∧
            Works sourceData proposal.stage (act sourceData proposal)""")
    return checks


def generate(binding, summary, submitted=None):
    count, k = summary["common"], summary["earliest"]
    require(type(count) is int and count >= 0 and (k is None or type(k) is int and 0 <= k <= 2),
            "E_EVIDENCE", "/timing", "natural count and optional stage", "invalid")
    names = ["ORProof.Timing."+n for n in DECLARATIONS]
    rows = REPORT.encode(summary["profiles"], "/profiles").decode()
    stage = "none" if k is None else f"(some {k})"
    code = f"""import ORProof.Timing
open ORProof.Delivery ORProof.Timing
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def sourceData : Source := readDelivery {literal(binding.allocation_text)} {literal(binding.manifest_text)}
def records : List Profile := readProfiles {literal(rows)}
theorem profilesExact : [0,1,2].map (profile sourceData) = records := by decide +kernel
theorem noDuplicates : ∀ k u, (choices sourceData k u).Nodup := distinct sourceData
theorem possibleExactly : ∀ k, possible sourceData k = true ↔ ∃ π, Works sourceData k π :=
  exists_policy sourceData
theorem actualBefore : possible sourceData 0 = true ↔ ∃ a, Common sourceData a :=
  before sourceData (by
    have h : 0 < sourceData.scenarios.length := by decide +kernel
    intro eq
    simp [eq] at h)
theorem fullRevelation : possible sourceData 2 = true ↔
    ∀ c ∈ sourceData.scenarios, ∃ a, Fits sourceData a c :=
  after sourceData (by
    have h : sourceData.scenarios.all (fun c => decide (c.capacity.length = 2)) = true := by decide +kernel
    exact fun _ hc => of_decide_eq_true (List.all_eq_true.mp h _ hc))
theorem commonCount : (choices sourceData 0 []).length = {count} := by decide +kernel
theorem firstStage : Earliest sourceData {stage} :=
  (earliest_exact sourceData {stage}).mp (by decide +kernel)
"""
    names.extend(["profilesExact", "noDuplicates", "possibleExactly", "actualBefore", "fullRevelation",
                  "commonCount", "firstStage"])
    if count == 1:
        code += """theorem uniqueSchedule :
    ∃ a, Common sourceData a ∧ ∀ b, Common sourceData b → b = a :=
  unique_common sourceData commonCount
"""
        names.extend(["ORProof.Timing.unique_common", "uniqueSchedule"])
    if count == 0 and k is not None:
        code += """theorem strictGap :
    (¬∃ a, Common sourceData a) ∧ ∀ c ∈ sourceData.scenarios, ∃ a, Fits sourceData a c :=
  separation sourceData (by
    have h : 0 < sourceData.scenarios.length := by decide +kernel
    intro eq
    simp [eq] at h) (by
    have h : sourceData.scenarios.all (fun c => decide (c.capacity.length = 2)) = true := by decide +kernel
    exact fun _ hc => of_decide_eq_true (List.all_eq_true.mp h _ hc))
    (by decide +kernel) (by decide +kernel)
"""
        names.extend(["ORProof.Timing.separation", "strictGap"])
    if submitted is not None:
        code += f"""def proposal : Submission := readSubmission {literal(submitted)}
theorem policyBound :
    proposal.schema = {literal(SCHEMA)} ∧ proposal.binding = {literal(binding.id)} ∧
    proposal.stage ≤ 2 ∧ outputs sourceData proposal = proposal.allocations ∧
    Works sourceData proposal.stage (act sourceData proposal) :=
  ⟨by decide +kernel, by decide +kernel, submitted sourceData proposal (by decide +kernel)⟩
"""
        names.extend(["ORProof.Timing.submitted", "policyBound"])
    return code + "".join(f"run_cmd ORProof.audit `{name}\n" for name in names), names


def certify(binding, summary, submitted=None):
    checks = obligations(binding, summary, submitted)
    code, names = checks.attach(*generate(binding, summary, submitted))
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Timing", "ORProof.Expected")
    require(built.returncode == 0, "E_KERNEL", "/build", "compiled timing checker", "failed")
    status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
    if status != "accepted":
        raise Diagnostic("E_KERNEL", "/timing", "checked original schedule profiles", log[-800:])
    return dict(module=kernel.digest(code), toolchain=version, axioms=axioms, binding=binding.id,
                allocation=kernel.digest(binding.allocation_text), manifest=kernel.digest(binding.manifest_text),
                translation="host_and_lean_json", business_optimality="open", implementation_refinement="open")
