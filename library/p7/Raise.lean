/- Loaded after Weighted.lean and the generated loop definitions. -/
open VectorGoal Weighted ORProof.Indexed
namespace Raise

variable (p : Inputs)

structure Inv (s : State) : Prop where
  binary : ∀ i, i < p.i1 → s.v0 i ≤ 1
  prices : ∀ e, e < p.i0 → 0 ≤ s.v2 e
  residual : ∀ i, i < p.i1 → 0 ≤ s.v1 i
  balance : ∀ i, i < p.i1 → charge p s.v2 i + s.v1 i = p.i4 i
  tight : ∀ i, i < p.i1 → s.v0 i = 1 → s.v1 i = 0

theorem start (h : validInput p) : Inv p (initial p) := by
  constructor
  · exact fun _ _ => Nat.zero_le _
  · exact fun _ _ => Int.le_refl 0
  · exact fun _ hi => weight p h hi
  · intro i _
    simp [initial, charge, zeroI]
  · intro i _; simp [initial]

theorem increment (z : QVec) (i e : Nat) (d : Int) (he : e < p.i0) :
    charge p (putI z e (z e + d)) i =
    charge p z i + ((if i = p.i2 e then d else 0) + (if i = p.i3 e then d else 0)) := by
  let extra := (if i = p.i2 e then d else 0) + (if i = p.i3 e then d else 0)
  change _ = charge p z i + extra
  conv => rhs; arg 2; rw [← single extra he]
  unfold charge
  rw [← plus]
  apply congrI
  intro j _
  by_cases h : j = e
  · subst j
    simp only [putI, if_true, extra]
    split <;> split <;> omega
  · simp [putI, h]

def marked (x : Vec) (i : Nat) (r d : Int) : Vec :=
  if r = d then put x i 1 else x

theorem markedAt (x : Vec) (i j : Nat) (r d : Int) :
    marked x i r d j = if j = i ∧ r = d then 1 else x j := by
  by_cases a : r = d <;> simp [marked, a, put]

def next (s : State) (e : Nat) : State :=
  let u := p.i2 e
  let v := p.i3 e
  let d := min (s.v1 u) (s.v1 v)
  ⟨marked (marked s.v0 u (s.v1 u) d) v (s.v1 v) d,
    putI (putI s.v1 u (s.v1 u - d)) v (s.v1 v - d),
    putI s.v2 e (s.v2 e + d)⟩

theorem stepEq (s : State) (e : Nat) : (machine p).step s e = next p s e := rfl

theorem keep (h : validInput p) (s : State) (e : Nat) (hs : Inv p s)
    (ok : (machine p).allowed s e) : Inv p (next p s e) := by
  have he : e < p.i0 := ok.1
  have empty : s.v0 (p.i2 e) + s.v0 (p.i3 e) = 0 := ok.2
  obtain ⟨a,b⟩ := endpoints p h he
  have uv := Nat.ne_of_lt a
  have vu := Ne.symm uv
  have ru := hs.residual _ (Nat.lt_trans a b)
  have rv := hs.residual _ b
  let d := min (s.v1 (p.i2 e)) (s.v1 (p.i3 e))
  have low : 0 ≤ d := by unfold d; omega
  have left : d ≤ s.v1 (p.i2 e) := by unfold d; omega
  have right : d ≤ s.v1 (p.i3 e) := by unfold d; omega
  constructor
  · intro i hi
    have prev := hs.binary i hi
    simp only [next, markedAt]
    repeat' first | omega | split
  · intro j hj
    have prev := hs.prices j hj
    have extra := hs.prices e he
    change 0 ≤ putI s.v2 e (s.v2 e + d) j
    unfold putI
    split <;> omega
  · intro i hi
    have prev := hs.residual i hi
    change 0 ≤ putI (putI s.v1 (p.i2 e) (s.v1 (p.i2 e) - d)) (p.i3 e) (s.v1 (p.i3 e) - d) i
    unfold putI
    split
    · omega
    · split <;> omega
  · intro i hi
    have prev := hs.balance i hi
    simp only [next, increment p _ i e _ he, putI]
    by_cases l : i = p.i2 e
    · subst i; simp only [if_true, if_neg uv]; omega
    by_cases r : i = p.i3 e
    · subst i; simp only [if_true, if_neg vu]; omega
    simp [l, r, prev]
  · intro i hi
    by_cases l : i = p.i2 e
    · subst i
      have prev : s.v0 (p.i2 e) = 0 := by omega
      simp [next, markedAt, putI, uv, prev]
      repeat' first | omega | split | intro
    by_cases r : i = p.i3 e
    · subst i
      have prev : s.v0 (p.i3 e) = 0 := by omega
      simp [next, markedAt, putI, vu, prev]
      repeat' first | omega | split | intro
    have prev := hs.tight i hi
    simpa [next, markedAt, putI, l, r] using prev

theorem bounded (s : State) (hs : Inv p s) : sumN p.i1 s.v0 ≤ p.i1 := by
  have one : ∀ n, sumN n (fun _ => 1) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [sumN, ih]
  exact Nat.le_trans (sumMono hs.binary) (Nat.le_of_eq (one p.i1))

theorem grows (h : validInput p) (s : State) (e : Nat) (hs : Inv p s) (ok : (machine p).allowed s e) :
    sumN p.i1 s.v0 + 1 ≤ sumN p.i1 (next p s e).v0 := by
  have empty : s.v0 (p.i2 e) + s.v0 (p.i3 e) = 0 := ok.2
  obtain ⟨a,b⟩ := endpoints p h ok.1
  have gain : ∃ j, j < p.i1 ∧ s.v0 j = 0 ∧ (next p s e).v0 j = 1 := by
    by_cases l : s.v1 (p.i2 e) ≤ s.v1 (p.i3 e)
    · refine ⟨p.i2 e, by omega, by omega, ?_⟩
      simp [next, markedAt, Nat.ne_of_lt a, Int.min_eq_left l]
    · refine ⟨p.i3 e, b, by omega, ?_⟩
      simp [next, markedAt, Int.min_eq_right (by omega : s.v1 (p.i3 e) ≤ s.v1 (p.i2 e))]
  obtain ⟨j, hj, old, now⟩ := gain
  have point : ∀ i, i < p.i1 →
      s.v0 i + (if i = j then 1 else 0) ≤ (next p s e).v0 i := by
    intro i hi
    have oldBound := hs.binary i hi
    by_cases eq : i = j
    · subst i; simp [old, now]
    simp only [if_neg eq, Nat.add_zero, next, markedAt]
    repeat' first | omega | split
  have inc := sumMono (v := fun i => s.v0 i + (if i = j then 1 else 0))
    (w := (next p s e).v0) point
  rw [sumAdd, sumOne _ _ hj] at inc
  exact inc

theorem certificate (h : validInput p) (s : State) (hs : Inv p s) :
    dual p s.v2 ∧ cost p s.v0 ≤ 2 * sumI p.i0 s.v2 := by
  refine ⟨⟨hs.prices, ?_⟩, ?_⟩
  · intro i hi
    have b := hs.balance i hi
    have a := hs.residual i hi
    omega
  let x : QVec := fun i => s.v0 i
  have tight : cost p s.v0 = sumI p.i1 (fun i => charge p s.v2 i * x i) := by
    unfold cost
    apply congrI
    intro i hi
    have b := hs.binary i hi
    by_cases z : s.v0 i = 0
    · simp [x,z]
    have pay := hs.balance i hi
    rw [hs.tight i hi (by omega), Int.add_zero] at pay
    simp [x, pay]
  rw [tight, countBoth p h, Int.mul_comm, ← scaleI]
  apply monoI
  intro e he
  obtain ⟨a,b⟩ := endpoints p h he
  have u := hs.binary _ (Nat.lt_trans a b)
  have v := hs.binary _ b
  exact Int.mul_le_mul_of_nonneg_left (by unfold x; omega) (hs.prices e he)

theorem active (s : State) :
    (machine p).guard s ↔ ∃ e, (machine p).allowed s e := by
  change (∃ e, e < p.i0 ∧ (0 : Int) < 1 - ↑(s.v0 (p.i2 e) + s.v0 (p.i3 e))) ↔
    ∃ e, e < p.i0 ∧ s.v0 (p.i2 e) + s.v0 (p.i3 e) = 0
  constructor <;> rintro ⟨e, he, hz⟩ <;> exact ⟨e, he, by omega⟩

theorem rankEq (s : State) : rank p s = p.i1 - sumN p.i1 s.v0 := by
  change ((p.i1 : Int) - ↑(sumN p.i1 s.v0)).toNat = _
  omega

end Raise

def vectorEvidence (p : Inputs) (h : validInput p) : Evidence p := by
  have right : ∀ e, e < p.i0 → p.i3 e < p.i1 := fun _ he => (endpoints p h he).2
  have left : ∀ e, e < p.i0 → p.i2 e < p.i1 :=
    fun e he => Nat.lt_trans (endpoints p h he).1 (right e he)
  refine ⟨⟨trivial, fun _ => ⟨left, right⟩⟩, Raise.Inv p, Raise.start p h, ?_⟩
  constructor
  · intro s hs
    have base := Raise.bounded p s hs
    refine ⟨base, ?_, left, right, fun e he =>
      ⟨left e he, right e he, Nat.ne_of_lt (endpoints p h he).1⟩⟩
    change 0 ≤ (p.i1 : Int) - ↑(sumN p.i1 s.v0)
    omega
  · exact fun s _ => (Raise.active p s).mp
  · intro s e hs _ ok
    rw [Raise.stepEq]
    exact Raise.keep p h s e hs ok
  · intro s e hs _ ok
    rw [Raise.stepEq, Raise.rankEq, Raise.rankEq]
    have high := Raise.bounded p _ (Raise.keep p h s e hs ok)
    have inc := Raise.grows p h s e hs ok
    omega
  · intro s hs stop
    change post p s.v0
    refine ⟨⟨fun i hi => ⟨Nat.zero_le _, hs.binary i hi⟩, ?_⟩, ?_⟩
    · intro e he
      have no : s.v0 (p.i2 e) + s.v0 (p.i3 e) ≠ 0 :=
        fun z => stop ((Raise.active p s).mpr ⟨e,he,z⟩)
      omega
    · intro x hx
      obtain ⟨valid, high⟩ := Raise.certificate p h s hs
      have low := original p h s.v2 valid x hx
      exact ⟨nonneg p h x, by omega⟩
