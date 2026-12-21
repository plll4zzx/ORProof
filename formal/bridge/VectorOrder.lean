import ORProof.VectorTask
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Bounds.Basic

namespace ORProof.VectorTask
open ORProof.Semantics

/-- The image of the feasible decisions, in original objective units. -/
def values (s : Model) : Set ℤ :=
  {v | ∃ p, inside (ORProof.VectorTask.variables s) p ∧ evaluate s p = some (true, v)}

/-- Even when the returned decision violates the contract, the independently
    certified optimum is attained. The returned value need not be optimal. -/
theorem exitLeast {s : Model} {p : Point} {v opt ref : Int} {ok : Bool}
    (h : Exit s p v opt ref ok) (dir : s.minimize = true) :
    IsLeast (values s) opt := by
  obtain ⟨w, hw, he, bound⟩ := h.1
  refine ⟨⟨w, hw, he⟩, ?_⟩
  rintro y ⟨q, hq, hy⟩
  simpa [betterValue, dir] using (bound q y hq hy).1

theorem exitGreatest {s : Model} {p : Point} {v opt ref : Int} {ok : Bool}
    (h : Exit s p v opt ref ok) (dir : s.minimize = false) :
    IsGreatest (values s) opt := by
  obtain ⟨w, hw, he, bound⟩ := h.1
  refine ⟨⟨w, hw, he⟩, ?_⟩
  rintro y ⟨q, hq, hy⟩
  simpa [betterValue, dir] using (bound q y hq hy).1

end ORProof.VectorTask
