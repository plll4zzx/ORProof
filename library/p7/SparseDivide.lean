/- Integer rounding after aggregating any collection of globally valid rows. -/
namespace ORProof.Half
open ORProof.Frame ORProof.Packed

theorem divide {t : Tree} {base : Packed.Sum} (target : Packed.Sum)
    (k : Nat) (slack : Planes) (src : Valid t base)
    (kp : 0 < k) (kw : k < 2^64)
    (equal : same (plus base.p (weighted k target).q 0)
      (plus (plus base.q (weighted k target).p 0) slack 0))
    (gap : (k : Int)*(target.r-1) < base.r) :
    Valid t target := by
  intro x n hx
  have h := src x n hx
  have e := same_ok x n _ _ equal
  simp only [plus_ok,zero,weighted,multiplied x n k kw] at e
  have s := value_nonneg hx.1 n slack
  apply Classical.byContradiction
  intro bad
  have pos := Int.mul_le_mul_of_nonneg_left (show 1 ≤ score x n target by omega)
    (show (0 : Int) ≤ k by omega)
  unfold score at pos h
  rw [Int.mul_sub,Int.mul_one] at gap
  rw [Int.mul_sub,Int.mul_add,Int.mul_one] at pos
  omega

end ORProof.Half
