import ORProof.Audit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function

noncomputable section
namespace ORProof.RealBounds

/-- Coefficients are in ascending order. Zero high coefficients are allowed. -/
def horner (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + x * horner x cs

/-- No assumption about the location of the split. Both sides must cover
    the original domain, including the split point if it is feasible. -/
theorem stitch {l r : ℝ → Prop} {g : ℝ → ℝ} (t : ℝ)
    (left : ∀ x, l x → x ≤ t → 0 ≤ g x)
    (right : ∀ x, t ≤ x → r x → 0 ≤ g x) :
    ∀ x, l x → r x → 0 ≤ g x := by
  intro x lo hi
  exact (le_total x t).elim (fun h => left x lo h) (fun h => right x h hi)

theorem least {s : Set ℝ} {f : ℝ → ℝ} {x v : ℝ}
    (feasible : x ∈ s) (value : f x = v)
    (bound : ∀ y ∈ s, 0 ≤ f y - v) : IsLeast (f '' s) v := by
  refine ⟨⟨x, feasible, value⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact sub_nonneg.mp (bound y hy)

theorem greatest {s : Set ℝ} {f : ℝ → ℝ} {x v : ℝ}
    (feasible : x ∈ s) (value : f x = v)
    (bound : ∀ y ∈ s, 0 ≤ v - f y) : IsGreatest (f '' s) v := by
  refine ⟨⟨x, feasible, value⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact sub_nonneg.mp (bound y hy)

theorem curvature {s : Set ℝ} (domain : Convex ℝ s) (a b c : ℝ) (ha : 0 ≤ a) :
    ConvexOn ℝ s (fun x => a*x^2 + b*x + c) := by
  refine ⟨domain, ?_⟩
  intro x _ y _ u v hu hv eq
  simp only [smul_eq_mul]
  have pos := mul_nonneg (mul_nonneg (mul_nonneg ha hu) hv) (sq_nonneg (x-y))
  have sub : v = 1 - u := by linarith
  rw [sub] at pos ⊢
  linarith only [pos]

end ORProof.RealBounds
