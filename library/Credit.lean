open VectorGoal

def vectorEvidence (p : Inputs) (h : validInput p) : Evidence p := by
  have n : 0 < p.i0 := h.2.1
  refine ⟨⟨trivial, fun _ => n⟩,
    fun s => (∀ i, i < p.i0 → s.v0 i ≤ 1) ∧ s.v1 0 ≤ (p.scale : Int), ?_, ?_⟩
  · exact ⟨fun _ _ => Nat.zero_le _, by simpa [initial] using h.2.2.1 0 n⟩
  constructor
  · intro s hs
    have base := hs.1 0 n
    refine ⟨base, ?_, n, fun _ _ => trivial⟩
    unfold rawRank
    omega
  · exact fun _ _ _ => ⟨0, n, rfl⟩
  · intro s a hs _ ok
    have eq : a = 0 := ok.2
    have le := hs.2
    constructor
    · intro i hi
      simp [machine, putI, put, eq, le]
      split
      · exact Nat.le_refl _
      · exact hs.1 i hi
    · simp [machine, putI, eq]
  · intro s a hs guard ok
    change s.v0 0 = 0 at guard
    have eq : a = 0 := ok.2
    have le := hs.2
    simp [machine, rank, rawRank, putI, put, eq, le, guard]
  · intro s hs done
    change ¬ s.v0 0 = 0 at done
    change post p s.v0
    refine ⟨⟨fun i hi => ⟨Nat.zero_le _, hs.1 i hi⟩, by omega⟩, ?_⟩
    intro y hy
    have a := hs.1 0 n
    have b := (hy.1 0 n).2
    have c := hy.2
    have e : s.v0 0 = y 0 := by omega
    simp [cost, e]
