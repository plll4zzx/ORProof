import ORProof.Indexed

namespace ORProof.Allocation
open Indexed Loop

def base (n : Nat) (p : Vec) := max (peak n p) ((sumN n p + 1) / 2)
def binary (n : Nat) (m : Vec) := ∀ j, j < n → m j < 2
def cost (n : Nat) (p m : Vec) :=
  max (sumN n (fun j => p j * m j)) (sumN n (fun j => p j * (1 - m j)))
def side (n : Nat) (p m : Vec) (b : Nat) :=
  sumN n (fun j => if m j = b then p j else 0)

variable {n : Nat} {p m : Vec} {f : Nat}

theorem score (p : Vec) (hm : binary n m) :
    cost n p m = max (side n p m 1) (side n p m 0) := by
  unfold cost side
  congr 1 <;> apply sumCongr <;> intro j hj <;> have h := hm j hj <;>
    (rcases (show m j = 0 ∨ m j = 1 by omega) with e | e <;> simp [e])

theorem total (p : Vec) (hm : binary n m) :
    side n p m 0 + side n p m 1 = sumN n p := by
  unfold side
  rw [← sumAdd]
  apply sumCongr
  intro j hj
  have h := hm j hj
  rcases (show m j = 0 ∨ m j = 1 by omega) with e | e <;> simp [e]

theorem reference (p : Vec) (hm : binary n m) : base n p ≤ cost n p m := by
  rw [score p hm]
  unfold base
  have h := total p hm
  refine Nat.max_le.mpr ⟨peakLe _ ?_, by omega⟩
  intro j hj
  have one : p j ≤ side n p m (m j) := by
    refine Nat.le_trans (Nat.le_of_eq (sumOne j (p j) hj).symm) (sumMono ?_)
    intro k _
    by_cases e : k = j
    · simp [e]
    · simp [e]
  have b := hm j hj
  rcases (show m j = 0 ∨ m j = 1 by omega) with e | e <;> rw [e] at one <;> omega

def small (n : Nat) (p : Vec) (k : Nat) := ∀ j, j < k → 3 * p j ≤ 2 * base n p
def selected (n : Nat) (p : Vec) (f : Nat) :=
  f < n ∧ (small n p n ∨ 2 * base n p < 3 * p f)

structure Cursor where
  first : Nat
  k : Nat

def scan (n : Nat) (p : Vec) : Machine Cursor Unit Nat where
  safe s := s.k ≤ n
  guard s := s.k < n
  allowed _ _ := True
  step s _ := if 2 * base n p < 3 * p s.k then ⟨s.k, n⟩ else ⟨s.first, s.k + 1⟩
  answer s := s.first

def seen (n : Nat) (p : Vec) (s : Cursor) :=
  s.k ≤ n ∧ s.first < n ∧ (small n p s.k ∨ 2 * base n p < 3 * p s.first)

theorem scanSound (hn : 0 < n) (post : Nat → Prop) (h : ∀ j, selected n p j → post j) :
    Within (scan n p) post (n+1) ⟨0,0⟩ := by
  have rules : Obligations (scan n p) post (seen n p) (fun s => n - s.k) := by
    refine ⟨fun _ hs => hs.1, fun _ _ _ => ⟨(), trivial⟩, ?_, ?_, ?_⟩
    · intro s _ hs hg _
      change s.k < n at hg
      simp only [scan, seen]
      split
      · exact ⟨Nat.le_refl _, hg, .inr (by assumption)⟩
      · refine ⟨hg, hs.2.1, hs.2.2.imp_left ?_⟩
        intro old j hj
        change j < s.k + 1 at hj
        by_cases e : j = s.k
        · subst j; omega
        · exact old j (by omega)
    · intro s _ _ hg _
      change s.k < n at hg
      simp only [scan]
      split <;> simp <;> omega
    · intro s hs hg
      change ¬s.k < n at hg
      have e : s.k = n := Nat.le_antisymm hs.1 (by omega)
      exact h s.first ⟨hs.2.1, by simpa only [e] using hs.2.2⟩
  exact sound _ _ rules ⟨0,0⟩ ⟨Nat.zero_le _, hn, .inl (fun j hj => (Nat.not_lt_zero j hj).elim)⟩

structure State where
  plan : Vec
  load : Vec
  i : Nat

def piece (p : Vec) (f i : Nat) (m : Vec) (b j : Nat) :=
  if position f j < i ∧ m j = b then p j else 0

def accounts (n : Nat) (p : Vec) (f : Nat) (s : State) :=
  ∀ b, s.load b = sumN n (piece p f s.i s.plan b)

def place (p : Vec) (f : Nat) (s : State) (a : Nat) : State :=
  let j := front f s.i
  ⟨put s.plan j a, put s.load a (s.load a + p j), s.i + 1⟩

theorem newPiece (p m : Vec) (f i a b k : Nat) :
    piece p f (i+1) (put m (front f i) a) b k =
    piece p f i m b k + (if k = front f i then (if b = a then p (front f i) else 0) else 0) := by
  by_cases eq : k = front f i
  · subst k; simp [piece, positionFront, put, eq_comm]
  · have ne : position f k ≠ i := fun e => eq (by rw [← frontPosition f k, e])
    have lt : position f k < i+1 ↔ position f k < i := by omega
    simp [piece, put, eq, lt]

variable {s : State}

theorem record (hf : f < n) (hi : s.i < n) (ha : accounts n p f s) (a : Nat) :
    accounts n p f (place p f s a) := by
  intro b
  simp only [place]
  rw [sumCongr (fun k _ => newPiece p s.plan f s.i a b k), sumAdd, sumOne _ _ (frontLt hf hi), ← ha]
  by_cases e : b = a <;> simp [put, e]

theorem accounted (h : accounts n p f s) : s.load 0 + s.load 1 ≤ sumN n p := by
  rw [h, h, ← sumAdd]
  apply sumMono
  intro k _
  unfold piece
  repeat' first | omega | split

theorem complete (hf : f < n) (hi : s.i = n) (h : accounts n p f s) (b : Nat) :
    s.load b = side n p s.plan b := by
  rw [h]
  apply sumCongr
  intro k hk
  simp [piece, hi, positionLt hf hk]

def least (x y : Nat) := if x ≤ y then x else y

theorem minimum (x y : Nat) :
    (least x y ≤ x ∧ least x y ≤ y) ∧ (least x y = x ∨ least x y = y) := by
  unfold least
  split <;> omega

/-- Local capacity, scaled by the denominator to cover B = 0 without division. -/
theorem capacity (a b q B z : Nat) (job : q ≤ B) (work : a+b+q ≤ 2*B)
    (left : z ≤ a+q) (right : z ≤ b+q)
    (cases : a = 0 ∨ 3*q ≤ 2*B ∨ 2*B < 3*a ∨ 2*B < 3*b) : 3*z ≤ 4*B := by
  omega

def pack (n : Nat) (p : Vec) (f : Nat) : Machine State Nat Vec where
  safe s := s.i ≤ n ∧ (s.i < n → front f s.i < n ∧ (s.i ≠ 0 → 1 ≤ s.i))
  guard s := s.i < n
  allowed s a := a < 2 ∧ s.load a = least (s.load 0) (s.load 1)
  step := place p f
  answer s := s.plan

def initial : State := ⟨fun _ => 0, fun _ => 0, 0⟩

def quality (n : Nat) (p m : Vec) :=
  binary n m ∧ 3 * cost n p m ≤ 4 * base n p ∧ (base n p = 0 → cost n p m = 0)

/-- Reachability facts independent of the capacity bound being analyzed. -/
structure Ledger (n : Nat) (p : Vec) (f : Nat) (s : State) : Prop where
  index : s.i ≤ n
  feasible : binary n s.plan
  ledger : accounts n p f s
  large : s.i = 0 ∨ small n p n ∨ 2 * base n p < 3 * s.load 0 ∨ 2 * base n p < 3 * s.load 1

structure Inv (n : Nat) (p : Vec) (f : Nat) (s : State) : Prop extends Ledger n p f s where
  bounded : ∀ b, b < 2 → 3 * s.load b ≤ 4 * base n p

theorem noWork (n : Nat) (p : Vec) (f : Nat) (m : Vec) (b : Nat) :
    sumN n (piece p f 0 m b) = 0 := by
  rw [sumCongr (w := fun _ => 0) (fun j _ => by simp [piece]), sumZero]

theorem startLedger (n : Nat) (p : Vec) (f : Nat) : Ledger n p f initial := by
  refine ⟨Nat.zero_le _, fun _ _ => Nat.zero_lt_succ 1, ?_, .inl rfl⟩
  intro b; simp [initial, noWork]

theorem start (n : Nat) (p : Vec) (f : Nat) : Inv n p f initial := by
  exact ⟨startLedger n p f, fun b _ => by simp [initial]⟩

theorem monotone (p : Vec) (f : Nat) (s : State) (a b : Nat) :
    s.load b ≤ (place p f s a).load b := by
  simp only [place, put]
  split
  · subst b; omega
  · exact Nat.le_refl _

theorem carried (hf : selected n p f) (hs : Ledger n p f s) {a : Nat} (ha : a < 2) :
    let t := place p f s a
    small n p n ∨ 2 * base n p < 3 * t.load 0 ∨ 2 * base n p < 3 * t.load 1 := by
  dsimp only
  rcases hs.large with e | h | h | h
  · rcases hf.2 with h | h
    · exact .inl h
    · have big : 2 * base n p < 3 * (place p f s a).load a := by
        simp only [place, put, if_pos rfl, e, front]
        simp; omega
      rcases (show a = 0 ∨ a = 1 by omega) with eq | eq <;> subst a
      · exact .inr (.inl big)
      · exact .inr (.inr big)
  · exact .inl h
  · exact .inr (.inl (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (monotone p f s a 0))))
  · exact .inr (.inr (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (monotone p f s a 1))))

theorem remaining (hf : f < n) (hs : Ledger n p f s) (hi : s.i < n) :
    s.load 0 + s.load 1 + p (front f s.i) ≤ 2 * base n p := by
  have work := accounted (record hf hi hs.ledger 0)
  simp [place, put] at work
  unfold base
  omega

theorem advanceLedger (hf : selected n p f) (hs : Ledger n p f s) (hi : s.i < n)
    {a : Nat} (ha : a < 2) : Ledger n p f (place p f s a) := by
  refine ⟨hi, ?_, record hf.1 hi hs.ledger a, .inr (carried hf hs ha)⟩
  intro k hk
  simp only [place, put]
  split
  · exact ha
  · exact hs.feasible k hk

theorem advance (hf : selected n p f) (hs : Inv n p f s) (hi : s.i < n)
    {a : Nat} (ha : a < 2) (guard : s.load a = least (s.load 0) (s.load 1)) :
    Inv n p f (place p f s a) := by
  have hj := frontLt hf.1 hi
  refine ⟨advanceLedger hf hs.toLedger hi ha, ?_⟩
  · intro b hb
    simp only [place, put]
    split
    · have mn := (minimum (s.load 0) (s.load 1)).1
      refine capacity _ _ _ _ _ (Nat.le_trans (lePeak hj) (Nat.le_max_left _ _))
        (remaining hf.1 hs.toLedger hi) (by omega) (by omega) ?_
      rcases hs.large with h | h | h
      · left; rw [hs.ledger, h, noWork]
      · exact .inr (.inl (h _ hj))
      · exact .inr (.inr h)
    · exact hs.bounded b hb

theorem finish (hf : f < n) (hs : Inv n p f s) (e : s.i = n) :
    quality n p s.plan := by
  refine ⟨hs.feasible, ?_⟩
  rw [score p hs.feasible, ← complete hf e hs.ledger, ← complete hf e hs.ledger]
  have h0 := hs.bounded 0 (by decide)
  have h1 := hs.bounded 1 (by decide)
  omega

theorem packSound (hf : selected n p f) :
    Within (pack n p f) (quality n p) (n+1) initial := by
  have rules : Obligations (pack n p f) (quality n p) (Inv n p f) (fun t => n - t.i) := by
    refine ⟨fun t ht => ⟨ht.index, fun hi => ⟨frontLt hf.1 hi, by omega⟩⟩, ?_, ?_, ?_, ?_⟩
    · intro t _ _
      rcases (minimum (t.load 0) (t.load 1)).2 with e | e
      · exact ⟨0, by decide, e.symm⟩
      · exact ⟨1, by decide, e.symm⟩
    · exact fun _ _ ht hg ha => advance hf ht hg ha.1 ha.2
    · intro t a _ hg _
      change t.i < n at hg
      simp only [pack, place]
      omega
    · intro t ht hg
      exact finish hf.1 ht (Nat.le_antisymm ht.index (Nat.le_of_not_lt hg))
  exact sound _ _ rules initial (start _ _ _)

theorem empty (p : Vec) : quality 0 p initial.plan := by
  simp [quality, binary, cost, sumN, base, peak]

end ORProof.Allocation
