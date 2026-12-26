/- A split lives only in its two children. The right half-space is derived
   from the left one, so a certificate cannot leave a hole in the domain. -/
namespace ORProof.Split
open ORProof.Frame ORProof.Packed ORProof.Half

def other (h : Packed.Sum) : Packed.Sum := ⟨h.q, h.p, 1 - h.r⟩

def Side (t : Tree) (h target : Packed.Sum) : Prop :=
  ∀ x n, Feas t n x → score x n h ≤ 0 → score x n target ≤ 0

theorem cover {t : Tree} {h target : Packed.Sum}
    (left : Side t h target) (right : Side t (other h) target) : Valid t target := by
  intro x n hx
  by_cases p : score x n h ≤ 0
  · exact left x n hx p
  · apply right x n hx
    simp only [score,other] at *
    omega

theorem weightScore (x : Point) (n k : Nat) (s : Packed.Sum) (hw : k < 2^64) :
    score x n (weighted k s) = (k : Int) * score x n s := by
  simp only [score,weighted,multiplied x n k hw,Int.mul_sub,Int.mul_add]

theorem leaf {t : Tree} {base : Packed.Sum} (h target : Packed.Sum)
    (k w : Nat) (slack : Planes) (globalRows : Valid t base)
    (kw : k < 2^64) (ww : w < 2^64)
    (equal : same (plus (join base (weighted w h)).p (weighted k target).q 0)
      (plus (plus (join base (weighted w h)).q (weighted k target).p 0) slack 0))
    (gap : (k : Int)*(target.r-1) < (join base (weighted w h)).r) :
    Side t h target := by
  intro x n hx localRow
  have bound : score x n (join base (weighted w h)) ≤ 0 := by
    rw [score_join,weightScore _ _ _ _ ww]
    exact Int.add_nonpos (globalRows x n hx)
      (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) localRow)
  have e := same_ok x n _ _ equal
  simp only [plus_ok,zero] at e
  have s := value_nonneg hx.1 n slack
  apply Classical.byContradiction
  intro bad
  have pos := Int.mul_le_mul_of_nonneg_left (show 1 ≤ score x n target by omega)
    (show (0 : Int) ≤ k by omega)
  rw [← weightScore _ _ _ _ kw] at pos
  unfold score at pos bound
  rw [Int.mul_sub,Int.mul_one] at gap
  simp only [Int.mul_one] at pos
  have r : (weighted k target).r = (k : Int) * target.r := rfl
  omega

end ORProof.Split
