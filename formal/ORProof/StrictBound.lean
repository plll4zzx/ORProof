import ORProof.FaceLink

/- Excluding contact with a row certificate strengthens only an integral
   normalized bound. Always compare with the original unrounded residual. -/
namespace ORProof.StrictBound
open Semantics FixedMap SymbolicMap FaceLink

def nextBound (k r z : Int) : Int :=
  if k * z = r then z + 1 else z

theorem rounded (k r z : Int) (lo : k * (z - 1) < r) (hi : r ≤ k * z) :
    k * (nextBound k r z - 1) ≤ r ∧ r < k * nextBound k r z := by
  unfold nextBound
  rw [Int.mul_sub, Int.mul_one] at lo
  split
  · simp only [Int.add_sub_cancel, Int.mul_add, Int.mul_one]
    omega
  · rw [Int.mul_sub, Int.mul_one]
    omega

theorem improves_iff (k r z : Int) (pos : 0 < k) (lo : k * (z - 1) < r)
    (hi : r ≤ k * z) : nextBound k r z = z + 1 ↔ k ∣ r := by
  constructor
  · intro h
    unfold nextBound at h
    split at h
    · exact ⟨z, by omega⟩
    · omega
  · rintro ⟨q, rfl⟩
    have eq : q = z := by
      by_cases h : q < z
      · exact False.elim ((Int.not_le.mpr lo)
          (Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt pos)))
      · by_cases h' : z < q
        · exact False.elim ((Int.not_le.mpr (Int.mul_lt_mul_of_pos_left h' pos)) hi)
        · omega
    simp [nextBound, eq]

theorem strict_cost (k r z v : Int) (pos : 0 < k) (hi : r ≤ k * z)
    (old : z ≤ v) (apart : k * v ≠ r) : r < k * v := by
  have low := Int.le_trans hi (Int.mul_le_mul_of_nonneg_left old (Int.le_of_lt pos))
  omega

theorem strengthen (t : Task) (p : Price) (z : Int) (pos : 0 < p.scale)
    (lo : p.scale * (z - 1) < residual t p.scale p.weights)
    (hi : residual t p.scale p.weights ≤ p.scale * z)
    (old : Transform.Bound (norm t) z)
    (apart : ∀ x, (problem t).feasible () x →
      p.scale * (norm t).cost x ≠ residual t p.scale p.weights) :
    Transform.Bound (norm t) (nextBound p.scale (residual t p.scale p.weights) z) := by
  intro x hx
  have lt := strict_cost _ _ _ _ pos hi (old x hx) (apart x hx)
  have floor := (rounded _ _ _ lo hi).1
  apply Int.le_of_not_gt
  intro bad
  exact (Int.not_le.mpr (Int.lt_of_le_of_lt floor lt))
    (Int.mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt bad) (Int.le_of_lt pos))

end ORProof.StrictBound
