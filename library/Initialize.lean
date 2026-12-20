open VectorGoal

def vectorEvidence (p : Inputs) (h : validInput p) : Evidence p where
  data := ⟨trivial, fun _ => h⟩
  inv := fun s => ∀ i, i < p.i0 → s i ≤ 1
  start := fun _ _ => Nat.zero_le _
  rules := by
    change 0 < p.i0 at h
    constructor
    · intro s hs
      have base := hs 0 h
      refine ⟨base, ?_, h, fun _ _ => trivial⟩
      unfold rawRank
      omega
    · exact fun _ _ _ => ⟨0, h, rfl⟩
    · intro s a hs _ _ i hi
      change put s a 1 i ≤ 1
      rw [put]
      split
      · exact Nat.le_refl _
      · exact hs i hi
    · intro s a _ guard allowed
      change s 0 = 0 at guard
      have eq : a = 0 := allowed.2
      simp [machine, rank, rawRank, put, eq, guard]
    · intro s hs done
      change ¬ s 0 = 0 at done
      change post p s
      refine ⟨⟨fun i hi => ⟨Nat.zero_le _, hs i hi⟩, ?_⟩, ?_⟩
      · omega
      · intro y hy
        have low : 1 ≤ y 0 := hy.2
        have high := hs 0 h
        simp [cost]
        omega
