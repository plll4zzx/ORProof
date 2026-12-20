/- Loaded after the generated VectorGoal declarations and Matching.lean. -/
open VectorGoal

namespace CoverLink

def graph (p : Inputs) (h : validInput p) : Matching.Graph where
  n := p.i1
  m := p.i0
  left := p.i2
  right := p.i3
  distinct := by
    intro e he
    have a := h.2.1 e he
    omega
  valid := by
    intro e he
    have a := h.1 e he
    omega

theorem active (p : Inputs) (h : validInput p) (s : Vec) :
    (machine p).guard s ↔ (Matching.machine (graph p h)).guard s := by
  rw [Matching.enabled]
  change (∃ e, e < p.i0 ∧ (0 : Int) < 1 - ↑(s (p.i2 e) + s (p.i3 e))) ↔
    ∃ e, e < p.i0 ∧ s (p.i2 e) + s (p.i3 e) = 0
  constructor <;> rintro ⟨e, he, hz⟩ <;> exact ⟨e, he, by omega⟩

theorem rankEq (p : Inputs) (s : Vec) : rank p s = p.i1 - sumN p.i1 s := by
  change ((p.i1 : Int) - ↑(sumN p.i1 s)).toNat = _
  omega

end CoverLink
open CoverLink

def vectorEvidence (p : Inputs) (h : validInput p) : Evidence p := by
  let g := graph p h
  have right : ∀ e, e < p.i0 → p.i3 e < p.i1 := g.valid
  have left : ∀ e, e < p.i0 → p.i2 e < p.i1 :=
    fun e he => Nat.lt_trans (g.distinct e he) (right e he)
  refine ⟨⟨trivial, fun _ => ⟨left, right⟩⟩, Matching.inv g, ?_, ?_⟩
  · constructor
    · exact fun _ _ => Nat.zero_le _
    · intro y _
      change sumN g.n (fun _ => 0) ≤ _
      rw [sumZero]
      exact Nat.zero_le _
  constructor
  · intro s hs
    have base : sumN p.i1 s ≤ p.i1 := Matching.bounded g s hs.1
    refine ⟨base, ?_, left, right, ?_⟩
    · change 0 ≤ (p.i1 : Int) - ↑(sumN p.i1 s)
      omega
    · intro e he
      refine ⟨left e he, right e he, ?_⟩
      have different : p.i2 e ≠ p.i3 e := Nat.ne_of_lt (g.distinct e he)
      -- Scanning all edges for the score also reads their endpoints.
      first | exact different | exact ⟨left, right, different⟩
  · intro s hs guard
    exact (Matching.rules g).progress s hs ((active p h s).mp guard)
  · intro s e hs guard ok
    exact (Matching.rules g).preserve s e hs ((active p h s).mp guard) ok
  · intro s e hs guard ok
    rw [rankEq, rankEq]
    exact (Matching.rules g).decrease s e hs ((active p h s).mp guard) ok
  · intro s hs stop
    have done : Matching.guarantee g s :=
      (Matching.rules g).exit s hs (fun hg => stop ((active p h s).mpr hg))
    change post p s
    refine ⟨⟨fun i hi => ⟨Nat.zero_le _, done.1 i hi⟩, ?_⟩, ?_⟩
    · intro e he
      have cover : 1 ≤ s (p.i2 e) + s (p.i3 e) := done.2.1 e he
      omega
    · intro y hy
      have good : Matching.covers g y := by
        intro e he
        change 1 ≤ y (p.i2 e) + y (p.i3 e)
        have cover := hy.2 e he
        omega
      rw [Nat.one_mul]
      exact done.2.2 y good
