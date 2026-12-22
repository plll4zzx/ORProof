/- Segment proofs track evaluation effects explicitly. Keep refinement's
   computation shortcuts out of the shared simp set in this module. -/
attribute [-simp] ORProof.StackRefinement.mc ORProof.StackRefinement.ce

namespace ORProof.FamilySource

/-- Relate a signed aggregate to a natural one only on the declared domain. -/
theorem castSum {n : Nat} {f : Nat → Int} {g : Indexed.Vec}
    (same : ∀ i, i < n → f i = ↑(g i)) : sumI n f = ↑(Indexed.sumN n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumI, Indexed.sumN, ih (fun i h => same i (by omega)), same n (by omega), Int.natCast_add]

end ORProof.FamilySource

run_cmd ORProof.audit `ORProof.FamilySource.castSum
run_cmd ORProof.audit `ORProof.StackPaths.certified
