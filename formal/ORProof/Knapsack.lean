import ORProof.Indexed

namespace ORProof.Knapsack
open Indexed

abbrev Values := Nat → Int
abbrev Table := Nat → Nat → Int

def sumI : Nat → Values → Int
  | 0, _ => 0
  | i+1, v => sumI i v + v i

def weight (w : Vec) (i : Nat) (x : Vec) := sumN i (fun j => w j * x j)
def value (v : Values) (i : Nat) (x : Vec) := sumI i (fun j => v j * (x j : Int))
def feasible (w : Vec) (i c : Nat) (x : Vec) :=
  (∀ j, j < i → x j < 2) ∧ weight w i x ≤ c

/-- Only entries inside the declared table are assumed. -/
structure Rows (w : Vec) (v : Values) (n W : Nat) (d : Table) : Prop where
  zero : ∀ c, c ≤ W → d 0 c = 0
  step : ∀ i c, i < n → c ≤ W →
    d (i+1) c = if w i ≤ c then max (d i c) (d i (c - w i) + v i) else d i c

def dp (w : Vec) (v : Values) : Table
  | 0, _ => 0
  | i+1, c =>
    if w i ≤ c then max (dp w v i c) (dp w v i (c - w i) + v i)
    else dp w v i c

theorem dpRows (w : Vec) (v : Values) (n W : Nat) : Rows w v n W (dp w v) := by
  constructor
  · intros; rw [dp]
  · intros; rw [dp]

variable {w : Vec} {v : Values} {n W i c : Nat} {d : Table} {x : Vec}

theorem splitLast (h : feasible w (i+1) c x) :
    (x i = 0 ∧ feasible w i c x) ∨
    (x i = 1 ∧ w i ≤ c ∧ feasible w i (c - w i) x) := by
  obtain ⟨bits, mass⟩ := h
  have prev : ∀ j, j < i → x j < 2 := fun j hj => bits j (by omega)
  change weight w i x + w i * x i ≤ c at mass
  have := bits i (by omega)
  rcases (show x i = 0 ∨ x i = 1 by omega) with e | e
  · simp [e] at mass
    exact .inl ⟨e, prev, mass⟩
  · simp [e] at mass
    exact .inr ⟨e, by omega, prev, by omega⟩

theorem upper (rows : Rows w v n W d) (hi : i ≤ n) (hc : c ≤ W) (h : feasible w i c x) :
    value v i x ≤ d i c := by
  induction i generalizing c with
  | zero => rw [rows.zero c hc]; exact Int.le_refl _
  | succ i ih =>
    change value v i x + v i * (x i : Int) ≤ d (i+1) c
    rw [rows.step i c hi hc]
    rcases splitLast h with ⟨e, prev⟩ | ⟨e, fits, prev⟩
    · have := ih (by omega) hc prev
      simp only [e, Int.ofNat_zero, Int.mul_zero, Int.add_zero]
      split <;> omega
    · have := ih (by omega) (show c - w i ≤ W by omega) prev
      simp only [e, Int.ofNat_one, Int.mul_one, if_pos fits]
      omega

/-- Backtracking skips the last item on ties, exactly as in the table program. -/
def recover (w : Vec) (d : Table) : Nat → Nat → Vec
  | 0, _ => fun _ => 0
  | i+1, c =>
    if d i c < d (i+1) c then put (recover w d i (c - w i)) i 1
    else put (recover w d i c) i 0

theorem prefixUnchanged (w : Vec) (v : Values) (x : Vec) (i b : Nat) :
    weight w i (put x i b) = weight w i x ∧ value v i (put x i b) = value v i x := by
  suffices ∀ j, j ≤ i →
      weight w j (put x i b) = weight w j x ∧ value v j (put x i b) = value v j x from
    this i (Nat.le_refl _)
  intro j hj
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨a, h⟩ := ih (by omega)
    have same : put x i b j = x j := if_neg (by omega)
    unfold weight at *
    unfold value at *
    simp only [sumN, sumI, a, h, same, and_self]

theorem appendBit (h : feasible w i c x) (hb : b < 2) (v : Values) :
    feasible w (i+1) (c + w i * b) (put x i b) ∧
    value v (i+1) (put x i b) = value v i x + v i * (b : Int) := by
  have here : put x i b i = b := if_pos rfl
  obtain ⟨mass, gain⟩ := prefixUnchanged w v x i b
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hj
    by_cases e : j = i
    · rw [e, here]; exact hb
    · rw [put, if_neg e]; exact h.1 j (by omega)
  · change weight w i (put x i b) + w i * put x i b i ≤ _
    rw [mass, here]; exact Nat.add_le_add_right h.2 _
  · change value v i (put x i b) + v i * (put x i b i : Int) = _
    rw [gain, here]

theorem witness (rows : Rows w v n W d) (hi : i ≤ n) (hc : c ≤ W) :
    feasible w i c (recover w d i c) ∧ value v i (recover w d i c) = d i c := by
  induction i generalizing c with
  | zero =>
    rw [rows.zero c hc]
    exact ⟨⟨fun j hj => (Nat.not_lt_zero j hj).elim, Nat.zero_le _⟩, rfl⟩
  | succ i ih =>
    have step := rows.step i c hi hc
    rw [recover]
    split
    next take =>
      have fits : w i ≤ c := by split at step <;> omega
      rw [if_pos fits] at step
      obtain ⟨h, eq⟩ := ih (by omega) (show c - w i ≤ W by omega)
      obtain ⟨ok, gain⟩ := appendBit h (by decide : 1 < 2) v
      rw [Nat.mul_one, Nat.sub_add_cancel fits] at ok
      simp only [eq, Int.ofNat_one, Int.mul_one] at gain
      exact ⟨ok, by omega⟩
    next skip =>
      obtain ⟨h, eq⟩ := ih (by omega) hc
      obtain ⟨ok, gain⟩ := appendBit h (by decide : 0 < 2) v
      simp only [Nat.mul_zero, Nat.add_zero] at ok
      simp only [eq, Int.ofNat_zero, Int.mul_zero, Int.add_zero] at gain
      exact ⟨ok, by split at step <;> omega⟩

theorem optimal (rows : Rows w v n W d) :
    feasible w n W (recover w d n W) ∧
    ∀ y, feasible w n W y → value v n y ≤ value v n (recover w d n W) := by
  obtain ⟨ok, eq⟩ := witness rows (Nat.le_refl n) (Nat.le_refl W)
  exact ⟨ok, fun _ hy => by rw [eq]; exact upper rows (Nat.le_refl n) (Nat.le_refl W) hy⟩

theorem solve (n W : Nat) (w : Vec) (v : Values) :
    feasible w n W (recover w (dp w v) n W) ∧
    ∀ y, feasible w n W y → value v n y ≤ value v n (recover w (dp w v) n W) :=
  optimal (dpRows w v n W)

end ORProof.Knapsack
