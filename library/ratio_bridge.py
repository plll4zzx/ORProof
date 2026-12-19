"""Link a finite, all-decisions lower certificate to the family objective in Lean."""
from core.math import scalar
from formal.analysis import render
from formal.indexed import require


def bridge(task, instance, certificate):
    # Only the certificate reconstructed by the host reaches this renderer.
    finite, declarations, scale = render(task, instance, certificate)
    require(scale == 1, "/lower", "integral B01 objective and reference", scale)
    data = dict(instance.parameters)
    n = scalar("Nat", data["n"], "/n")
    jobs = [scalar("Nat", x, "/p") for x in data["p"]]
    row = certificate["comparison"]
    base = scalar("Nat", row["benchmark"], "/benchmark")
    lower = scalar("Rat", certificate["lower"], "/lower")
    upper = task.guarantee.amount
    args = " ".join(f"⟨m {j}, hm {j} (by decide)⟩" for j in range(n))
    bits = "".join(f"  have bit{j} := hm {j} (by decide)\n" for j in range(n))
    prefix = finite[finite.index("set_option"):finite.index("run_cmd")]
    source = f"""
namespace Witness
{prefix}end Witness

def witnessJobs : Vec := fun j => ({jobs} : List Nat)[j]?.getD 0

theorem boundLink : lowerBound {n} witnessJobs = {base} := by decide

theorem objectiveLink (m : Vec) (hm : binary {n} m) :
    Witness.cost {args} = (objective {n} witnessJobs m : Int) := by
{bits}  simp [Witness.cost, objective, witnessJobs, sumN] <;> omega

theorem classFloor (A : Outputs) (num den : Int)
    (positive : 0 < den) (factor : den ≤ num)
    (total : totalSolutions A) (guarantee : satisfiesRatio A num den) :
    {lower.numerator} * den ≤ {lower.denominator} * num := by
  obtain ⟨⟨m, out⟩, valid⟩ := total {n} witnessJobs
  have hm := valid m out
  have h := guarantee {n} witnessJobs m out
  rw [boundLink, ← objectiveLink m hm] at h
  exact Witness.checkedFloor {args} num den positive factor rfl h
"""
    names = [f"Witness.{x}" for x in declarations] + ["boundLink", "objectiveLink", "classFloor"]
    if lower == upper and base > 0:
        # Every legal execution on this input attains the bound, and at least one exists.
        source += f"""
theorem worstInput :
    (∃ r, actual {n} witnessJobs r) ∧ 0 < lowerBound {n} witnessJobs ∧
    ∀ r, actual {n} witnessJobs r → violation {n} witnessJobs r = 0 := by
  refine ⟨existsRun _ _, by rw [boundLink]; decide, ?_⟩
  intro r tr
  have upper := transferOK _ _ _ tr
  let m := r.plan
  have hm : binary {n} m := (memberOK _ _).2 m ⟨r, tr, rfl⟩
  have lo := (Witness.checkedOptimum {args} rfl).2
  rw [objectiveLink m hm] at lo
  unfold violation at upper ⊢
  rw [boundLink] at upper ⊢
  unfold m at lo
  omega

theorem tightRatio :
    (∃ A, totalSolutions A ∧ satisfiesRatio A {upper.numerator} {upper.denominator}) ∧
    (∀ A num den, 0 < den → den ≤ num → totalSolutions A → satisfiesRatio A num den →
      {lower.numerator} * den ≤ {lower.denominator} * num) := by
  exact ⟨⟨allOutputs, checkedPerformance.1, checkedPerformance.2.1⟩, classFloor⟩
"""
        names.extend(["worstInput", "tightRatio"])
    source += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
    return source, names
