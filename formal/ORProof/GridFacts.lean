import ORProof.Audit

namespace ORProof.GridFacts

/-- An inverse description of the cells that may contain a given marker.
    Rows and columns are mathematical integers. Actual array bounds are
    separate obligations at the read and write sites. -/
def Marked (cells : Int → Int) (width tag : Int) (allows : Int → Int → Prop) : Prop :=
  ∀ i j, 0 ≤ j → j < width → cells (i * width + j) = tag → allows i j

variable {cells : Int → Int} {width tag x i j : Int} {allows : Int → Int → Prop}

theorem coordinates {a b : Int}
    (lo : 0 ≤ j) (hi : j < width) (lb : 0 ≤ b) (ub : b < width)
    (same : i * width + j = a * width + b) : i = a ∧ j = b := by
  have ordered (u v : Int) (h : u < v) : u * width + width ≤ v * width := by
    have mul := Int.mul_le_mul_of_nonneg_right (show u + 1 ≤ v by omega)
      (show 0 ≤ width by omega)
    simpa only [Int.add_mul, Int.one_mul] using mul
  by_cases lt : i < a
  · have := ordered i a lt
    omega
  by_cases gt : a < i
  · have := ordered a i gt
    omega
  have eq : i = a := by omega
  subst a
  omega

theorem initial (different : x ≠ tag) :
    Marked (fun _ => x) width tag allows :=
  fun _ _ _ _ e => False.elim (different e)

theorem clear {pos : Int} (before : Marked cells width tag allows) (different : x ≠ tag) :
    Marked (fun k => if k = pos then x else cells k) width tag allows := by
  intro a b lb ub hit
  dsimp only at hit
  split at hit
  · exact False.elim (different hit)
  · exact before a b lb ub hit

theorem write (before : Marked cells width tag allows)
    (lo : 0 ≤ j) (hi : j < width) (permit : x = tag → allows i j) :
    Marked (fun k => if k = i * width + j then x else cells k) width tag allows := by
  intro a b lb ub hit
  dsimp only at hit
  split at hit
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := coordinates lb ub lo hi eq
    exact permit hit
  · exact before a b lb ub hit

theorem read (before : Marked cells width tag allows)
    (hit : cells (i * width + j) = tag) (lo : 0 ≤ j) (hi : j < width) :
    allows i j := before i j lo hi hit

end ORProof.GridFacts
