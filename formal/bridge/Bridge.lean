import ORProof
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.Field.Basic

namespace ORProof

/-- Changing the input order preserves the result of the entire loop. -/
theorem permuted_run {xs ys : List Nat} (h : xs.Perm ys) :
    run prefixProgram xs (xs.length + 1) start =
    run prefixProgram ys (ys.length + 1) start := by
  rw [prefix_correct xs, prefix_correct ys]
  exact congrArg Outcome.done h.sum_eq

run_cmd audit `ORProof.permuted_run

def openLeft : Set ℝ := {x | 0 < x ∧ x ≤ 1}

/-- A finite greatest lower bound need not be the value of any feasible decision. -/
theorem unattained : IsGLB openLeft 0 ∧ ¬ ∃ x, IsLeast openLeft x := by
  constructor
  · constructor
    · intro x hx
      exact hx.1.le
    · intro b lower
      by_contra h
      have pos : 0 < b := lt_of_not_ge h
      have feasible : min (b / 2) 1 ∈ openLeft :=
        ⟨lt_min (half_pos pos) zero_lt_one, min_le_right _ _⟩
      exact (not_lt_of_ge (lower feasible))
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self pos))
  · rintro ⟨x, feasible, least⟩
    have smaller := half_lt_self feasible.1
    have member : x / 2 ∈ openLeft := ⟨half_pos feasible.1, smaller.le.trans feasible.2⟩
    exact (not_lt_of_ge (least member)) smaller

run_cmd audit `ORProof.unattained

end ORProof
