import ORProof
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace ORProof

/-- Changing the input order preserves the result of the entire loop. -/
theorem permuted_run {xs ys : List Nat} (h : xs.Perm ys) :
    run prefixProgram xs (xs.length + 1) start =
    run prefixProgram ys (ys.length + 1) start := by
  rw [prefix_correct xs, prefix_correct ys]
  exact congrArg Outcome.done h.sum_eq

run_cmd audit `ORProof.permuted_run

end ORProof
