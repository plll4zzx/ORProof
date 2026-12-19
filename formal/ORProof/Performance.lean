import ORProof.Analysis
import ORProof.Allocation

namespace ORProof.Performance
open Allocation Indexed Analysis Loop

inductive Branch where
  | empty | zero | first | small | largeLeft | largeRight
  deriving DecidableEq

/-- Unnormalized coordinates. B remains a variable, so equality at the threshold is exact. -/
structure Point where
  branch : Branch
  B : Nat
  a : Nat
  b : Nat
  q : Nat
  z : Nat

def common (x : Point) :=
  0 < x.B ∧ x.q ≤ x.B ∧ x.a + x.b + x.q ≤ 2 * x.B ∧
    x.z ≤ x.a + x.q ∧ x.z ≤ x.b + x.q

def region (x : Point) : Prop :=
  match x.branch with
  | .empty | .zero => x.B = 0 ∧ x.z = 0
  | .first => common x ∧ x.a = 0 ∧ x.b = 0
  | .small => common x ∧ 3 * x.q ≤ 2 * x.B
  | .largeLeft => common x ∧ 2 * x.B < 3 * x.q ∧ 2 * x.B < 3 * x.a
  | .largeRight => common x ∧ 2 * x.B < 3 * x.q ∧ 2 * x.B < 3 * x.b

def classify (i B a q : Nat) : Branch :=
  if i = 0 then .first
  else if 3 * q ≤ 2 * B then .small
  else if 2 * B < 3 * a then .largeLeft else .largeRight

def project (n : Nat) (p : Vec) (f : Nat) (s : State) (u : Nat) : Point :=
  let q := p (front f s.i)
  ⟨classify s.i (base n p) (s.load 0) q, base n p, s.load 0, s.load 1, q, s.load u + q⟩

/-- A projected point must occur on this particular execution. -/
def Appears (n : Nat) (p : Vec) (f : Nat) : State → List Nat → Point → Prop
  | _, [], _ => False
  | s, u :: us, x => x = project n p f s u ∨ Appears n p f (place p f s u) us x

variable {n f u : Nat} {p m : Vec} {s : State}

theorem projection (pos : 0 < base n p) (hf : selected n p f) (hs : Ledger n p f s)
    (hi : s.i < n) (allowed : (pack n p f).allowed s u) : region (project n p f s u) := by
  have hj := frontLt hf.1 hi
  have job : p (front f s.i) ≤ base n p := Nat.le_trans (lePeak hj) (Nat.le_max_left _ _)
  have mn := (minimum (s.load 0) (s.load 1)).1
  have eq : s.load u = least (s.load 0) (s.load 1) := allowed.2
  have c : common (project n p f s u) :=
    ⟨pos, job, remaining hf.1 hs hi, Nat.add_le_add_right (eq ▸ mn.1) _,
      Nat.add_le_add_right (eq ▸ mn.2) _⟩
  unfold region
  have br : (project n p f s u).branch =
      classify s.i (base n p) (s.load 0) (p (front f s.i)) := rfl
  rw [br]
  unfold classify
  by_cases e : s.i = 0
  · rw [if_pos e]
    have idle (b : Nat) : s.load b = 0 := by rw [hs.ledger, e, noWork]
    exact ⟨c, idle 0, idle 1⟩
  · rw [if_neg e]
    by_cases little : 3 * p (front f s.i) ≤ 2 * base n p
    · rw [if_pos little]; exact ⟨c, little⟩
    · rw [if_neg little]
      have large : 2 * base n p < 3 * p (front f s.i) := by omega
      by_cases left : 2 * base n p < 3 * s.load 0
      · rw [if_pos left]; exact ⟨c, large, left⟩
      · rw [if_neg left]
        refine ⟨c, large, ?_⟩
        change 2 * base n p < 3 * s.load 1
        rcases hs.large with h | h | h | h
        · contradiction
        · exact False.elim (Nat.not_le_of_lt large (h _ hj))
        · contradiction
        · exact h

/-- For each machine, either its load never changed, or its final value was produced
    by a legal placement along the given suffix. This proof does not use Inv.bounded. -/
theorem lastLoad (hf : selected n p f) (hs : Ledger n p f s)
    {us : List Nat} (tr : Trace (pack n p f) s us m) :
    binary n m ∧ (0 < base n p → ∀ d, d < 2 → side n p m d = s.load d ∨
      ∃ x, region x ∧ x.B = base n p ∧ x.z = side n p m d ∧ Appears n p f s us x) := by
  induction us generalizing s with
  | nil =>
    have e := Nat.le_antisymm hs.index (Nat.le_of_not_lt (show ¬s.i < n from tr.2.1))
    have out : m = s.plan := tr.2.2
    rw [out]
    exact ⟨hs.feasible, fun _ d _ => .inl (complete hf.1 e hs.ledger d).symm⟩
  | cons a tail ih =>
    have hi : s.i < n := tr.2.1
    have legal : (pack n p f).allowed s a := tr.2.2.1
    obtain ⟨feasible, next⟩ := ih (advanceLedger hf hs hi legal.1) tr.2.2.2
    refine ⟨feasible, ?_⟩
    intro pos d hd
    rcases next pos d hd with h | ⟨x, hx, hb, hz, occurs⟩
    · by_cases eq : d = a
      · subst d
        refine .inr ⟨project n p f s a, projection pos hf hs hi legal, rfl, ?_, .inl rfl⟩
        rw [h]; simp [project, place, put]
      · left; rw [h]; simp [place, put, eq]
    · exact .inr ⟨x, hx, hb, hz, .inr occurs⟩

structure Run where
  scans : List Unit
  first : Nat
  actions : List Nat
  plan : Vec

def execution (n : Nat) (p : Vec) (r : Run) : Prop :=
  if n = 0 then r.scans = [] ∧ r.first = 0 ∧ r.actions = [] ∧ r.plan = initial.plan
  else Trace (scan n p) ⟨0, 0⟩ r.scans r.first ∧
       Trace (pack n p r.first) initial r.actions r.plan

def origin (n : Nat) (p : Vec) (r : Run) (x : Point) : Prop :=
  if n = 0 then x.branch = .empty
  else if base n p = 0 then x.branch = .zero
  else Appears n p r.first initial r.actions x

def relation (n : Nat) (p : Vec) (r : Run) (x : Point) : Prop :=
  x.B = base n p ∧ x.z = cost n p r.plan ∧ origin n p r x

theorem zeroCost (hm : binary n m) (hz : base n p = 0) : cost n p m = 0 := by
  rw [score p hm]
  have work := total p hm
  unfold base at hz
  omega

theorem coverage (n : Nat) (p : Vec) (r : Run) (tr : execution n p r) :
    binary n r.plan ∧ ∃ x, region x ∧ relation n p r x := by
  by_cases empty : n = 0
  · subst n
    refine ⟨fun j hj => (Nat.not_lt_zero j hj).elim,
      ⟨.empty, 0, 0, 0, 0, 0⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · simp [base, peak, sumN]
    · simp [cost, sumN]
    · simp [origin]
  · rw [execution, if_neg empty] at tr
    have sel := exitPost (scanSound (by omega : 0 < n) (selected n p) (fun _ h => h)) tr.1
    obtain ⟨hm, loads⟩ := lastLoad sel (startLedger n p r.first) tr.2
    refine ⟨hm, ?_⟩
    by_cases hz : base n p = 0
    · refine ⟨⟨.zero, 0, 0, 0, 0, 0⟩, ⟨rfl, rfl⟩, hz.symm, (zeroCost hm hz).symm, ?_⟩
      simp [origin, empty, hz]
    · have pos : 0 < base n p := by omega
      obtain ⟨d, hd, hcost⟩ : ∃ d, d < 2 ∧ cost n p r.plan = side n p r.plan d := by
        rw [score p hm]
        by_cases h : side n p r.plan 1 ≤ side n p r.plan 0
        · exact ⟨0, by decide, Nat.max_eq_right h⟩
        · exact ⟨1, by decide, Nat.max_eq_left (by omega)⟩
      rcases loads pos d hd with h | ⟨x, valid, hb, eq, occurs⟩
      · have lower := reference p hm
        rw [hcost, h] at lower
        exact False.elim (Nat.not_le_of_lt pos lower)
      · refine ⟨x, valid, hb, eq.trans hcost.symm, ?_⟩
        simpa only [origin, if_neg empty, if_neg hz] using occurs

/-- Cross multiplication keeps the sign of the violation, including at B = 0. -/
def gap (z B : Nat) : Int := 3 * (z : Int) - 4 * (B : Int)

theorem domination (n : Nat) (p : Vec) :
    Dominates (execution n p) region (relation n p)
      (fun r => gap (cost n p r.plan) (base n p)) (fun x => gap x.z x.B) := by
  intro r x _ _ h
  dsimp only
  rw [h.1, h.2.1]
  exact Int.le_refl _

end ORProof.Performance
