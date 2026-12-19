import ORProof.Audit
import Std

namespace ORProof

/-- The comparison is in the problem's original direction. No assumption of attainment. -/
structure Optimization (I X C : Type) where
  domain : I → Prop
  feasible : I → X → Prop
  cost : I → X → C
  noWorse : C → C → Prop

namespace Optimization

variable {I X C : Type} (p : Optimization I X C)

def Optimal (i : I) (x : X) : Prop :=
  p.feasible i x ∧ ∀ y, p.feasible i y → p.noWorse (p.cost i x) (p.cost i y)

def HasOptimum (i : I) : Prop := ∃ x, p.Optimal i x

/-- A decision procedure needs data in Type as well as a proof in Prop. -/
structure Solver where
  choose : I → X
  correct : ∀ i, p.domain i → p.Optimal i (choose i)

theorem Solver.exists_optimum {p : Optimization I X C} (s : Solver p) :
    ∀ i, p.domain i → p.HasOptimum i :=
  fun i hi => ⟨s.choose i, s.correct i hi⟩

/-- A bound alone does not supply a decision. Feasibility and attainment are separate. -/
theorem close {i : I} {x : X} {b : C}
    (dual : ∀ y, p.feasible i y → p.noWorse b (p.cost i y))
    (feasible : p.feasible i x) (attains : p.cost i x = b) : p.Optimal i x := by
  refine ⟨feasible, ?_⟩
  rw [attains]
  exact dual

end Optimization

/-- A certified lower bound gives a sufficient condition for a minimization ratio.
    The converse need not hold when the lower bound is loose. -/
theorem ratio_of_lower {num den cost lower optimum : Nat}
    (_positive : 0 < den) (_factor : den ≤ num)
    (bound : lower ≤ optimum) (localCheck : den * cost ≤ num * lower) :
    den * cost ≤ num * optimum :=
  Nat.le_trans localCheck (Nat.mul_le_mul_left num bound)

theorem ratio_of_upper {num den cost upper optimum : Nat}
    (_positive : 0 < den) (_factor : den ≤ num)
    (bound : optimum ≤ upper) (localCheck : den * upper ≤ num * cost) :
    den * optimum ≤ num * cost :=
  Nat.le_trans (Nat.mul_le_mul_left den bound) localCheck

run_cmd audit `ORProof.Optimization.Solver.exists_optimum
run_cmd audit `ORProof.Optimization.close
run_cmd audit `ORProof.ratio_of_lower
run_cmd audit `ORProof.ratio_of_upper

end ORProof
