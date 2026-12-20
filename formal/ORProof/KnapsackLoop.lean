import ORProof.Knapsack
import ORProof.TableLoop

namespace ORProof.Knapsack
open Indexed
open TableLoop

variable {w : Vec} {v : Values} {n W : Nat} {d : Table}

/-- This is the inner iteration after computing the previous row's base address. -/
def entry (w : Vec) (v : Values) (i c : Nat) (prev : Memory Int) :=
  if w i ≤ c then max (prev c) (prev (c - w i) + v i) else prev c

theorem entryLocal (w : Vec) (v : Values) (width : Nat) : Local width (entry w v) := by
  intro i c hc a b agree
  unfold entry
  rw [agree c hc, agree (c - w i) (by omega)]

/-- The subtraction in the flat program cannot cross a row under the take guard. -/
theorem takeAddress (i c z width : Nat) (guard : z ≤ c) (bound : c < width) :
    i * width + c - z = i * width + (c - z) ∧ c - z < width := by omega

def flat (w : Vec) (v : Values) (n W : Nat) : Table :=
  row (W+1) (fill (W+1) (entry w v) 0 n)

theorem flatSpec : Rows w v n W d ↔ Spec (W+1) n (entry w v) 0 d := by
  constructor
  · intro h
    exact ⟨fun c hc => h.zero c (by omega), fun i c hi hc => h.step i c hi (by omega)⟩
  · intro h
    exact ⟨fun c hc => h.init c (by omega), fun i c hi hc => h.next i c hi (by omega)⟩

theorem flatRows (w : Vec) (v : Values) (n W : Nat) : Rows w v n W (flat w v n W) :=
  flatSpec.mpr (computed (entryLocal w v (W+1)) n 0)

/-- History is auxiliary proof state. The branch reads only the table and the accumulator. -/
structure Cursor where
  chosen : Vec
  used : Nat
  history : Vec

def initial : Cursor := ⟨fun _ => 0, 0, fun _ => 0⟩

def backward (w : Vec) (W : Nat) (d : Table) (k : Nat) (s : Cursor) : Cursor :=
  let room := W - s.used
  let take := decide (d k room < d (k+1) room)
  let used := if take then s.used + w k else s.used
  ⟨if take then put s.chosen k 1 else s.chosen, used, put s.history k used⟩

def result (w : Vec) (n W : Nat) (d : Table) : Cursor :=
  descend (backward w W d) n initial

def Recovered (w : Vec) (n W : Nat) (d : Table) (j : Nat) (s : Cursor) : Prop :=
  j ≤ n ∧ s.used ≤ W ∧ s.used = s.history j ∧ s.history n = 0 ∧
  (∀ i, i < j → s.chosen i = 0) ∧
  ∀ k, j ≤ k → k < n →
    let room := W - s.history (k+1)
    s.chosen k = (if d k room < d (k+1) room then 1 else 0) ∧
    s.history k = s.history (k+1) + w k * s.chosen k

theorem backwardPreserves (rows : Rows w v n W d) (k : Nat) (s : Cursor)
    (h : Recovered w n W d (k+1) s) : Recovered w n W d k (backward w W d k s) := by
  obtain ⟨hk, bound, atHead, start, empty, suffix⟩ := h
  let t := backward w W d k s
  have hist : ∀ j, k < j → t.history j = s.history j := by
    intro j gt
    simp [t, backward, put, Nat.ne_of_gt gt]
  have prior : ∀ j, j ≠ k → t.chosen j = s.chosen j := by
    intro j ne
    simp [t, backward]
    split <;> simp [put, ne]
  have choice : t.chosen k = (if d k (W-s.used) < d (k+1) (W-s.used) then 1 else 0) := by
    simp [t, backward]
    split <;> simp [put, empty k (by omega)]
  have mass : t.used = s.used + w k * t.chosen k := by
    rw [choice]
    simp only [t, backward, decide_eq_true_eq]
    split <;> simp
  have record : t.history k = t.used := by simp [t, backward, put]
  refine ⟨by omega, ?_, record.symm, (hist n hk).trans start, ?_, ?_⟩
  · change t.used ≤ W
    rw [mass, choice]
    split
    next take =>
      have recurrence := rows.step k (W-s.used) hk (by omega)
      have fits : w k ≤ W-s.used := by
        by_cases fit : w k ≤ W-s.used
        · exact fit
        · rw [if_neg fit] at recurrence
          omega
      rw [Nat.mul_one]
      omega
    next => simpa using bound
  · intro j hj
    exact (prior j (by omega)).trans (empty j (by omega))
  · intro i hi lt
    change t.chosen i = (if d i (W - t.history (i+1)) < d (i+1) (W - t.history (i+1))
                          then 1 else 0) ∧ t.history i = t.history (i+1) + w i * t.chosen i
    rw [hist (i+1) (by omega)]
    by_cases e : i = k
    · subst i
      rw [← atHead, record]
      exact ⟨choice, mass⟩
    · rw [prior i e, hist i (by omega)]
      exact suffix i (by omega) lt

theorem recovered (rows : Rows w v n W d) :
    Recovered w n W d 0 (result w n W d) := by
  apply complete (inv := Recovered w n W d) (backwardPreserves rows)
  exact ⟨by omega, Nat.zero_le _, rfl, rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩

theorem resultTrace (rows : Rows w v n W d) :
    Backtrack w n W d (result w n W d).chosen (result w n W d).history :=
  ⟨(recovered rows).2.2.2.1, fun i hi => (recovered rows).2.2.2.2.2 i (Nat.zero_le _) hi⟩

def runTable (w : Vec) (v : Values) (n W : Nat) : Cursor :=
  result w n W (flat w v n W)

/-- No recurrence, valid trace, feasibility or optimality premise is required. -/
theorem runOptimal (w : Vec) (v : Values) (n W : Nat) :
    let s := runTable w v n W
    s.used ≤ W ∧ s.used = weight w n s.chosen ∧ feasible w n W s.chosen ∧
    value v n s.chosen = flat w v n W n W ∧
    ∀ y, feasible w n W y → value v n y ≤ value v n s.chosen := by
  have rows := flatRows w v n W
  obtain ⟨_, bound, atHead, _⟩ := recovered rows
  obtain ⟨mass, rest⟩ := backtrackOptimal rows (resultTrace rows)
  exact ⟨bound, atHead.trans mass, rest⟩

/-- Agreement includes every observed cell, choice and intermediate accumulator,
    not just the objective. The instance checker need not reduce a large circuit. -/
theorem matchesRun {x used : Vec} (rows : Rows w v n W d) (tr : Backtrack w n W d x used) :
    let s := runTable w v n W
    (∀ i c, i ≤ n → c ≤ W → d i c = flat w v n W i c) ∧
    (∀ k, k ≤ n → used k = s.history k) ∧ (∀ k, k < n → x k = s.chosen k) := by
  have flatOK := flatRows w v n W
  have same : ∀ i c, i ≤ n → c ≤ W → d i c = flat w v n W i c := by
    intro i c hi hc
    exact TableLoop.unique (entryLocal w v _) (flatSpec.mp rows) (flatSpec.mp flatOK) hi (by omega)
  let s := runTable w v n W
  have other : Backtrack w n W (flat w v n W) s.chosen s.history := resultTrace flatOK
  have suffix : ∀ t k : Nat, k ≤ n → n ≤ k + t →
      used k = s.history k ∧ (k < n → x k = s.chosen k) := by
    intro t
    induction t with
    | zero =>
      intro k hk e
      have eq : k = n := by omega
      subst k
      exact ⟨tr.start.trans other.start.symm, fun _ => by omega⟩
    | succ t ih =>
      intro k hk e
      by_cases lt : k < n
      · have next := (ih (k+1) lt (by omega)).1
        obtain ⟨bit, mass⟩ := tr.step k lt
        obtain ⟨bit', mass'⟩ := other.step k lt
        rw [next, same k _ hk (by omega), same (k+1) _ lt (by omega), ← bit'] at bit
        exact ⟨by rw [mass, mass', next, bit], fun _ => bit⟩
      · exact ih k hk (by omega)
  exact ⟨same, fun k hk => (suffix n k hk (by omega)).1,
         fun k hk => (suffix n k (by omega) (by omega)).2 hk⟩

end ORProof.Knapsack
