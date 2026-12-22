namespace ORProof.RollingStep

theorem sourceSum (n : Nat) (f : Nat → Int) :
    FamilySource.sumI n f = Knapsack.sumI n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FamilySource.sumI, Knapsack.sumI, ih]

/-- Translate the binary domain and witness, including empty vectors.
    The competitor is arbitrary and independent of the reconstruction. -/
theorem sourceOptimal : typedGoal := by
  intro c n v w m
  obtain ⟨r,ok,⟨x,xs,answer,len,point,feasible,best,_⟩,unique⟩ := contract w v n c
  refine ⟨r,ok,⟨x,?_,⟨?_,feasible.2⟩,?_⟩,unique⟩
  · rw [answer]
    congr 1
    apply List.ext_getElem
    · simpa using len
    · intro i hi hj
      have h := point i (by omega)
      simp [hi] at h
      simpa using h
  · intro i hi
    have := feasible.1 i hi
    omega
  · rintro y ⟨bits,cap⟩
    rw [sourceSum,sourceSum]
    apply best y
    refine ⟨?_,cap⟩
    intro i hi
    have := bits i hi
    omega

end ORProof.RollingStep
run_cmd ORProof.audit `ORProof.RollingStep.sourceSum
run_cmd ORProof.audit `ORProof.RollingStep.sourceOptimal
