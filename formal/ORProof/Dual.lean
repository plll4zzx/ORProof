import Std

/- Homogeneous rational LP proofs. All quantities share a positive denominator
   and each input inequality is cleared with its own positive scale. -/
namespace ORProof.Dual

theorem accumulate {a s : Int} (m : Int) (hm : 0 ≤ m) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    0 ≤ m * a + s := Int.add_nonneg (Int.mul_nonneg hm ha) hs

theorem weakDual {cost bound gap : Int} (h : 0 ≤ gap) (eq : cost - bound = gap) :
    bound ≤ cost := by omega

theorem transfer {X : Type} {allowed : X → Prop} {g : X → Int} {lo : Int}
    {Z : Type} {relaxed : Z → Prop} {c : Z → Int} (f : X → Z)
    (link : ∀ x, allowed x → relaxed (f x) ∧ c (f x) ≤ g x)
    (bound : ∀ z, relaxed z → lo ≤ c z) : ∀ x, allowed x → lo ≤ g x := by
  intro x hx
  obtain ⟨feasible, cost⟩ := link x hx
  exact Int.le_trans (bound _ feasible) cost

end ORProof.Dual
