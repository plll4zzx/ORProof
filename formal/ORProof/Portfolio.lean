import Std

/- All objective values are expressed in one positive integer unit.
   The feasible value is u for minimization and l for maximization.
   v denotes any possible optimum in the verified interval. -/
namespace ORProof.Portfolio

variable {l v u d n rhs : Int}

theorem fixedMin (lo : l ≤ v) (den : 0 < d) (stop : (u - l) * d ≤ rhs) :
    (u - v) * d ≤ rhs :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ d)) stop

theorem fixedMax (hi : v ≤ u) (den : 0 < d) (stop : (u - l) * d ≤ rhs) :
    (v - l) * d ≤ rhs :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (by omega : 0 ≤ d)) stop

theorem optimumMin (lo : l ≤ v) (den : 0 < d) (num : 0 ≤ n)
    (stop : (u - l) * d ≤ l * n) : (u - v) * d ≤ v * n :=
  Int.le_trans (fixedMin lo den stop) (Int.mul_le_mul_of_nonneg_right lo num)

theorem optimumMax (nonneg : 0 ≤ l) (lo : l ≤ v) (hi : v ≤ u) (den : 0 < d)
    (stop : (u - l) * d ≤ u * n) : (v - l) * d ≤ v * n := by
  rw [Int.sub_mul] at stop ⊢
  by_cases h : n ≤ d
  · have rel := Int.mul_le_mul_of_nonneg_right hi (by omega : 0 ≤ d - n)
    rw [Int.mul_sub, Int.mul_sub] at rel
    omega
  · have := Int.mul_le_mul_of_nonneg_left (by omega : d ≤ n) (by omega : 0 ≤ v)
    have := Int.mul_nonneg nonneg (by omega : 0 ≤ d)
    omega

end ORProof.Portfolio
