import ORProof.Audit
import ORProof.Knapsack
import ORProof.TableLoop

/- A single working row with arbitrary traversal order and one witness per update.
   Neither disjoint old/new storage nor nonzero offsets are assumed. -/
namespace ORProof.InPlace
open TableLoop

structure Order (width : Nat) where
  col : Nat → Nat
  pos : Nat → Nat
  inRange : ∀ k, k < width → col k < width
  visited : ∀ c, c < width → pos c < width
  left : ∀ k, k < width → pos (col k) = k
  right : ∀ c, c < width → col (pos c) = c

def descending (width : Nat) : Order width where
  col k := width - 1 - k
  pos k := width - 1 - k
  inRange := by intros; omega
  visited := by intros; omega
  left := by intros; omega
  right := by intros; omega

def ascending (width : Nat) : Order width :=
  ⟨id, id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

variable {α β : Type} {width : Nat} (o : Order width)
abbrev Action (α β : Type) := Nat → Nat → Memory α → α × β

/-- Both the value and recovery decision must be independent of overwritten cells. -/
def Safe (f : Action α β) : Prop :=
  ∀ i c, c < width → ∀ a b,
    (∀ j, j < width → o.pos c ≤ o.pos j → a j = b j) → f i c a = f i c b

def passRow (f : Action α β) (i : Nat) (a : Memory α) (empty : β) :
    Nat → Memory (α × β)
  | 0 => fun c => (a c, empty)
  | k+1 =>
    let prev := passRow f i a empty k
    let c := o.col k
    let result := f i c (fun j => (prev j).1)
    fun j => if j = c then result else prev j

variable {o} {f : Action α β}

theorem cut (safe : Safe o f) (i : Nat) (a : Memory α) (empty : β) (k : Nat)
    (bound : k ≤ width) (c : Nat) (hc : c < width) :
    passRow o f i a empty k c = if o.pos c < k then f i c a else (a c, empty) := by
  induction k generalizing c with
  | zero => simp [passRow]
  | succ k ih =>
    have h : k < width := bound
    simp only [passRow]
    by_cases eq : c = o.col k
    · subst c
      rw [if_pos rfl, o.left k h, if_pos (Nat.lt_succ_self k)]
      apply safe i _ hc
      intro j hj ge
      rw [o.left k h] at ge
      simp only [ih (by omega) j hj, if_neg (Nat.not_lt.mpr ge)]
    · have ne : o.pos c ≠ k := by
        intro same
        exact eq ((o.right c hc).symm.trans (congrArg o.col same))
      rw [if_neg eq, ih (by omega) c hc]
      split <;> split <;> first | rfl | omega

theorem complete (safe : Safe o f) (i : Nat) (a : Memory α) (empty : β)
    (c : Nat) (hc : c < width) :
    passRow o f i a empty width c = f i c a := by
  rw [cut safe i a empty width (Nat.le_refl _) c hc, if_pos (o.visited c hc)]

structure State (α β : Type) where
  current : Memory α
  marks : Nat → Memory β

def rows (o : Order width) (f : Action α β) (seed : Memory α) (empty : β) :
    Nat → State α β
  | 0 => ⟨seed, fun _ _ => empty⟩
  | i+1 =>
    let prev := rows o f seed empty i
    let cells := passRow o f i prev.current empty width
    ⟨fun c => (cells c).1, fun j => if j = i then fun c => (cells c).2 else prev.marks j⟩

/-- Only the current value row persists. The reference table is proof data. -/
theorem rows_correct (safe : Safe o f) (n : Nat) (seed : Memory α) (empty : β)
    (a : Nat → Memory α) (init : ∀ c, c < width → seed c = a 0 c)
    (step : ∀ i, i < n → ∀ c, c < width → (f i c (a i)).1 = a (i+1) c) :
    let r := rows o f seed empty n
    (∀ c, c < width → r.current c = a n c) ∧
    ∀ i, i < n → ∀ c, c < width → r.marks i c = (f i c (a i)).2 := by
  induction n with
  | zero => exact ⟨init, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨values, marks⟩ := ih (fun i hi => step i (by omega))
    have next : ∀ c, c < width →
        passRow o f n (rows o f seed empty n).current empty width c = f n c (a n) := by
      intro c hc
      rw [complete safe _ _ _ c hc]
      exact safe n c hc _ _ (fun j hj _ => values j hj)
    constructor
    · intro c hc
      simp only [rows, next c hc, step n (by omega) c hc]
    · intro i hi c hc
      by_cases eq : i = n
      · subst i
        simp only [rows, if_true, next c hc]
      · simp only [rows, if_neg eq, marks i (by omega) c hc]

/-- Value cells and row-major witness cells can be stored separately.
    A false write guard leaves both arrays unchanged. -/
structure Buffer (α β : Type) where
  value : Memory α
  mark : Memory β

abbrev Guard (α : Type) := Nat → Nat → Memory α → Bool

def update (width : Nat) (f : Action α β) (g : Guard α) (i c : Nat) (s : Buffer α β) : Buffer α β :=
  if g i c s.value then
    let pair := f i c s.value
    ⟨fun x => if x = c then pair.1 else s.value x,
     fun x => if x = i * width + c then pair.2 else s.mark x⟩
  else s

def inner (o : Order width) (f : Action α β) (g : Guard α) (i : Nat) (s : Buffer α β) :
    Nat → Buffer α β
  | 0 => s
  | k+1 => update width f g i (o.col k) (inner o f g i s k)

def outer (o : Order width) (f : Action α β) (g : Guard α) (seed : Memory α) (empty : β) :
    Nat → Buffer α β
  | 0 => ⟨seed, fun _ => empty⟩
  | i+1 => inner o f g i (outer o f g seed empty i) width

def Skips (width : Nat) (f : Action α β) (g : Guard α) (empty : β) : Prop :=
  ∀ i c, c < width → ∀ a, g i c a = false → f i c a = (a c, empty)

theorem address {i c n : Nat} (hi : i < n) (hc : c < width) :
    i * width + c < n * width := by
  have h := Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at h
  omega

theorem disjoint {i j c d : Nat} (hc : c < width) (hd : d < width) (h : i ≠ j ∨ c ≠ d) :
    i * width + c ≠ j * width + d := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := address lt hc
    omega
  · subst j
    omega
  · have := address gt hd
    omega

variable {g : Guard α} {empty : β}

theorem buffer_cut (safe : Safe o f) (skips : Skips width f g empty)
    (i : Nat) (s : Buffer α β) (a : Memory α)
    (old : ∀ c, c < width → s.value c = a c)
    (clear : ∀ c, c < width → s.mark (i*width+c) = empty)
    (k : Nat) (hk : k ≤ width) :
    let b := inner o f g i s k
    (∀ c, c < width → (b.value c, b.mark (i*width+c)) = passRow o f i a empty k c) ∧
    ∀ j, j ≠ i → ∀ c, c < width → b.mark (j*width+c) = s.mark (j*width+c) := by
  induction k with
  | zero =>
    exact ⟨fun c hc => Prod.ext (old c hc) (clear c hc), fun _ _ _ _ => rfl⟩
  | succ k ih =>
    have col := o.inRange k hk
    obtain ⟨here, other⟩ := ih (by omega)
    let prev := inner o f g i s k
    have prior : ∀ c, c < width → k ≤ o.pos c →
        (prev.value c, prev.mark (i*width+c)) = (a c, empty) := by
      intro c hc ge
      unfold prev
      rw [here c hc, cut safe _ _ _ _ (by omega) _ hc, if_neg (by omega)]
    have copy : f i (o.col k) prev.value = f i (o.col k) a := by
      apply safe i _ col
      intro j hj ge
      rw [o.left k hk] at ge
      exact congrArg Prod.fst (prior j hj ge)
    constructor
    · intro c hc
      by_cases eq : c = o.col k
      · subst c
        rw [cut safe _ _ _ _ hk _ hc, o.left k hk, if_pos (by omega), ← copy]
        cases h : g i (o.col k) prev.value
        · rw [skips i _ col _ h]
          have e : prev.mark (i*width+o.col k) = empty :=
            congrArg Prod.snd (prior (o.col k) col (by rw [o.left k hk]; exact Nat.le_refl _))
          simp only [inner, update, ← show prev = inner o f g i s k from rfl, h, Bool.false_eq_true,
                     if_false, e]
        · simp only [inner, update, ← show prev = inner o f g i s k from rfl, h, if_true]
      · have ne := disjoint (i := i) (j := i) hc col (Or.inr eq)
        simp only [inner, update, passRow, if_neg eq, if_neg ne]
        split <;> simpa only [if_neg eq, if_neg ne] using here c hc
    · intro j ne c hc
      have diff := disjoint (i := j) (j := i) hc col (Or.inl ne)
      simp only [inner, update, if_neg diff]
      split <;> simpa only [if_neg diff] using other j ne c hc

theorem buffer_correct (safe : Safe o f) (skips : Skips width f g empty)
    (seed : Memory α) (n : Nat) :
    let r := rows o f seed empty n
    let b := outer o f g seed empty n
    (∀ c, c < width → b.value c = r.current c) ∧
    ∀ j c, c < width → b.mark (j*width+c) = if j < n then r.marks j c else empty := by
  induction n with
  | zero =>
    constructor
    · intro c hc; rfl
    · intro j c hc
      simp [outer]
  | succ n ih =>
    obtain ⟨values, marks⟩ := ih
    have clear : ∀ c, c < width → (outer o f g seed empty n).mark (n*width+c) = empty :=
      fun c hc => by rw [marks n c hc, if_neg (Nat.lt_irrefl _)]
    obtain ⟨here, other⟩ := buffer_cut safe skips n _ _ values clear width (Nat.le_refl _)
    constructor
    · exact fun c hc => congrArg Prod.fst (here c hc)
    · intro j c hc
      by_cases eq : j = n
      · subst j
        simp only [outer, rows, if_pos (Nat.lt_succ_self n), if_true]
        exact congrArg Prod.snd (here c hc)
      · simp only [outer, other j eq c hc, marks j c hc, rows, if_neg eq]
        split <;> split <;> first | rfl | omega

/-- A forward scan can be safe when dependencies point to higher coordinates.
    A stage of an inventory calculation compares holding at c with replenishing. -/
def replenish (width : Nat) (charge : Nat → Nat → Int) : Action Int Nat :=
  fun i c a =>
    if c+1 < width ∧ a (c+1) + charge i c < a c then (a (c+1) + charge i c, c+1)
    else (a c, c)

theorem replenish_safe (width : Nat) (charge : Nat → Nat → Int) :
    Safe (ascending width) (replenish width charge) := by
  intro i c hc a b same
  have here := same c hc (Nat.le_refl _)
  by_cases available : c+1 < width
  · have there := same (c+1) available (Nat.le_succ c)
    simp only [replenish, here, there]
  · simp [replenish, available, here]

/-- Values alone can hide a dependence on an overwritten cell. -/
def staleMarker : Action Nat Nat :=
  fun _ c a => (1, if c = 0 then 0 else a (c-1))

theorem equal_values_wrong_mark :
    let seed : Memory Nat := fun _ => 0
    let r := passRow (ascending 2) staleMarker 0 seed 0 2
    (∀ c, c < 2 → (r c).1 = (staleMarker 0 c seed).1) ∧
    (r 1).2 ≠ (staleMarker 0 1 seed).2 := by
  constructor
  · intro c hc
    have e : c = 0 ∨ c = 1 := by omega
    rcases e with rfl | rfl <;> rfl
  · decide

theorem marker_not_safe : ¬Safe (ascending 2) staleMarker := by
  intro safe
  apply equal_values_wrong_mark.2
  exact congrArg Prod.snd (complete safe 0 (fun _ => 0) 0 1 (by decide))

end ORProof.InPlace

namespace ORProof.InPlace.Selection
open Indexed Knapsack

/-- A mathematical instance with strict improvement, signed rewards and zero
    weights. Connection to any particular executable is a separate obligation. -/
def decideCell (w : Vec) (v : Values) : Action Int Bool :=
  fun i c a =>
    if w i ≤ c ∧ a c < a (c - w i) + v i then (a (c - w i) + v i, true)
    else (a c, false)

variable (w : Vec) (v : Values) (n W : Nat)

theorem backward_safe : Safe (descending (W+1)) (decideCell w v) := by
  intro i c hc a b agree
  have here := agree c hc (Nat.le_refl _)
  have prior := agree (c - w i) (by omega) (by simp only [descending]; omega)
  simp only [decideCell, here, prior]

def solveRows : State Int Bool := rows (descending (W+1)) (decideCell w v) (fun _ => 0) false n

/-- Every saved positive decision has a feasible predecessor. -/
theorem solved :
    let r := solveRows w v n W
    (∀ c, c ≤ W → r.current c = dp w v n c) ∧
    ∀ i, i < n → ∀ c, c ≤ W →
      (r.marks i c = true ↔ dp w v i c < dp w v (i+1) c) ∧
      (r.marks i c = true → w i ≤ c) := by
  have step : ∀ i, i < n → ∀ c, c < W+1 →
      (decideCell w v i c (dp w v i)).1 = dp w v (i+1) c := by
    intros
    simp only [dp, decideCell]
    split <;> split <;> simp only <;> omega
  obtain ⟨values, marks⟩ := rows_correct (backward_safe w v W) n (fun _ => 0)
    false (dp w v) (fun _ _ => rfl) step
  refine ⟨fun c hc => values c (by omega), ?_⟩
  intro i hi c hc
  unfold solveRows
  rw [marks i hi c (by omega), (dpRows w v n W).step i c hi hc]
  simp only [decideCell]
  split <;> split <;> simp <;> omega

def unwind (marks : Nat → Nat → Bool) : Nat → Nat → Vec
  | 0, _ => fun _ => 0
  | k+1, c => if marks k c then put (unwind marks k (c - w k)) k 1
              else put (unwind marks k c) k 0

theorem recovery (k c : Nat) (hk : k ≤ n) (hc : c ≤ W) :
    unwind w (solveRows w v n W).marks k c = recover w (dp w v) k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [unwind, recover, ((solved w v n W).2 k hk c hc).1]
    split <;> rw [ih _ (by omega) (by omega)]

theorem optimality :
    let r := solveRows w v n W
    let x := unwind w r.marks n W
    feasible w n W x ∧ value v n x = r.current W ∧
    ∀ y, feasible w n W y → value v n y ≤ value v n x := by
  dsimp only
  rw [recovery w v n W _ _ (by omega) (by omega), (solved w v n W).1 W (by omega)]
  have h := dpRows w v n W
  exact ⟨(optimal h).1, (witness h (Nat.le_refl n) (Nat.le_refl W)).2, (optimal h).2⟩

def improves : Guard Int :=
  fun i c a => decide (w i ≤ c ∧ a c < a (c - w i) + v i)

theorem skips (width : Nat) : Skips width (decideCell w v) (improves w v) false := by
  intro i c _ a h
  simp only [improves, decide_eq_false_iff_not] at h
  exact if_neg h

def packed := outer (descending (W+1)) (decideCell w v) (improves w v) (fun _ => 0) false n

def readMark (b : Buffer Int Bool) (i c : Nat) := b.mark (i*(W+1)+c)

theorem predecessor (i c : Nat) (hi : i < n) (hc : c ≤ W) :
    i*(W+1)+c < n*(W+1) ∧
    readMark W (packed w v n W) i c = (solveRows w v n W).marks i c ∧
    (readMark W (packed w v n W) i c = true → w i ≤ c) := by
  have bound : c < W+1 := by omega
  have same := (buffer_correct (backward_safe w v W) (skips w v _) (fun _ => 0) n).2 i c bound
  rw [if_pos hi] at same
  refine ⟨address hi bound, same, ?_⟩
  intro used
  exact ((solved w v n W).2 i hi c hc).2 (same.symm.trans used)

theorem packedOptimal :
    let b := packed w v n W
    let x := unwind w (readMark W b) n W
    feasible w n W x ∧ value v n x = b.value W ∧
    ∀ y, feasible w n W y → value v n y ≤ value v n x := by
  have agree : ∀ k, k ≤ n → ∀ c, c ≤ W →
      unwind w (readMark W (packed w v n W)) k c =
      unwind w (solveRows w v n W).marks k c := by
    intro k hk c hc
    induction k generalizing c with
    | zero => rfl
    | succ k ih =>
      rw [unwind, unwind, (predecessor w v n W k c hk hc).2.1]
      split <;> rw [ih (by omega) _ (by omega)]
  have same : (packed w v n W).value W = (solveRows w v n W).current W :=
    (buffer_correct (backward_safe w v W) (skips w v _) (fun _ => 0) n).1 W (by omega)
  dsimp only
  rw [agree n (Nat.le_refl _) W (Nat.le_refl _), same]
  exact optimality w v n W

/-- Tail-recursive recovery. A subtraction that would go negative blocks,
    and the skip branch does not write a zero over an existing value. -/
def restore (marks : Nat → Nat → Bool) : Nat → Nat → Vec → Option Vec
  | 0, _, x => some x
  | i+1, c, x =>
    if marks i c then
      if w i ≤ c then restore marks i (c - w i) (put x i 1) else none
    else restore marks i c x

/-- The part of the vector not yet visited must be blank. The processed
    suffix is preserved, even for a starting state in the middle of recovery. -/
theorem restore_eq (marks : Nat → Nat → Bool)
    (fits : ∀ i, i < n → ∀ c, c ≤ W → marks i c = true → w i ≤ c)
    (k c : Nat) (hk : k ≤ n) (hc : c ≤ W) (x : Vec) (blank : ∀ j, j < k → x j = 0) :
    restore w marks k c x = some (fun j => if j < k then unwind w marks k c j else x j) := by
  induction k generalizing c x with
  | zero => simp [restore]
  | succ i ih =>
    rw [restore, unwind]
    by_cases take : marks i c = true
    · have yes := fits i hk c hc take
      have prior : ∀ j, j < i → put x i 1 j = 0 := by
        intro j hj
        rw [put, if_neg (by omega), blank j (by omega)]
      rw [if_pos take, if_pos yes, ih _ (by omega) (by omega) _ prior]
      congr 1
      funext j
      simp only [if_pos take, put]
      repeat' first | rfl | omega | split | subst j
    · rw [if_neg take, ih _ (by omega) hc _ (fun j hj => blank j (by omega))]
      congr 1
      funext j
      have zero := blank i (by omega)
      simp only [if_neg take, put]
      repeat' first | rfl | omega | split | subst j

theorem restoreOptimal :
    let b := packed w v n W
    ∃ x, restore w (readMark W b) n W (fun _ => 0) = some x ∧
      feasible w n W x ∧ value v n x = b.value W ∧
      ∀ y, feasible w n W y → value v n y ≤ value v n x := by
  let marks := readMark W (packed w v n W)
  have tail : ∀ k c j, k ≤ j → unwind w marks k c j = 0 := by
    intro k c j hj
    induction k generalizing c with
    | zero => rfl
    | succ k ih =>
      rw [unwind]
      split <;> rw [put, if_neg (by omega), ih _ (by omega)]
  refine ⟨unwind w marks n W, ?_, packedOptimal w v n W⟩
  rw [restore_eq w n W marks (fun i hi c hc => (predecessor w v n W i c hi hc).2.2)
    n W (Nat.le_refl _) (Nat.le_refl _) _ (fun _ _ => rfl)]
  congr 1
  funext j
  split
  · rfl
  · exact (tail n W j (by omega)).symm

/-- A feasible but strictly suboptimal decision from the same recurrence in the wrong order. -/
theorem forward_counterexample :
    let w := fun i : Nat => if i = 0 then 1 else 2
    let v := fun i : Nat => if i = 0 then (2 : Int) else 3
    let r := rows (ascending 3) (decideCell w v) (fun _ => 0) false 2
    let x := unwind w r.marks 2 2
    let y : Vec := fun i => if i = 1 then 1 else 0
    feasible w 2 2 x ∧ feasible w 2 2 y ∧ value v 2 x < value v 2 y ∧
      r.current 2 ≠ value v 2 x := by
  have bits : ∀ z : Vec, z 0 < 2 → z 1 < 2 → ∀ j, j < 2 → z j < 2 := by
    intro z a b j hj
    have e : j = 0 ∨ j = 1 := by omega
    rcases e with rfl | rfl <;> assumption
  exact ⟨⟨bits _ (by decide) (by decide), by decide⟩,
         ⟨bits _ (by decide) (by decide), by decide⟩, by decide, by decide⟩

end ORProof.InPlace.Selection

run_cmd ORProof.audit `ORProof.InPlace.cut
run_cmd ORProof.audit `ORProof.InPlace.complete
run_cmd ORProof.audit `ORProof.InPlace.rows_correct
run_cmd ORProof.audit `ORProof.InPlace.replenish_safe
run_cmd ORProof.audit `ORProof.InPlace.equal_values_wrong_mark
run_cmd ORProof.audit `ORProof.InPlace.marker_not_safe
run_cmd ORProof.audit `ORProof.InPlace.Selection.backward_safe
run_cmd ORProof.audit `ORProof.InPlace.Selection.solved
run_cmd ORProof.audit `ORProof.InPlace.Selection.recovery
run_cmd ORProof.audit `ORProof.InPlace.Selection.optimality
run_cmd ORProof.audit `ORProof.InPlace.Selection.forward_counterexample
run_cmd ORProof.audit `ORProof.InPlace.address
run_cmd ORProof.audit `ORProof.InPlace.disjoint
run_cmd ORProof.audit `ORProof.InPlace.buffer_cut
run_cmd ORProof.audit `ORProof.InPlace.buffer_correct
run_cmd ORProof.audit `ORProof.InPlace.Selection.skips
run_cmd ORProof.audit `ORProof.InPlace.Selection.predecessor
run_cmd ORProof.audit `ORProof.InPlace.Selection.packedOptimal
run_cmd ORProof.audit `ORProof.InPlace.Selection.restore_eq
run_cmd ORProof.audit `ORProof.InPlace.Selection.restoreOptimal
