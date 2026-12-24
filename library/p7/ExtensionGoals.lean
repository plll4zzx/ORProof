import ORProof.Audit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Filter Topology
set_option maxHeartbeats 2000000
set_option linter.unusedTactic false
set_option linter.unusedVariables false

-- The runner fills each search site twice, first with alternatives, then with
-- just the successful proof. Only public, locally pinned statements enter here.

-- Nonlinear. Replace the fixed quartic by a family, then change the domain.
theorem quartic (a x : ℝ) : 0 ≤ x^4 - 2*a*x^2 + a^2 := by
  -- search

theorem restricted (a x : ℝ) (hx : 0 ≤ x) : 0 ≤ x * (x - a)^2 := by
  -- search

theorem outerIntervals (x : ℝ) (region : x ≤ -1 ∨ 1 ≤ x) : 1 ≤ x^2 := by
  -- search

theorem lostDomain : (-1 : ℝ) * (-1 - 2)^2 < 0 := by
  -- search

-- Convex. Find the minimizer and a nonnegative Lagrange multiplier separately.
theorem primal (a b : ℝ) (h : a ≤ b) :
    ∃ q : ℝ, b ≤ q ∧ ∀ x : ℝ, b ≤ x → (q-a)^2 ≤ (x-a)^2 := by
  -- search

theorem freeMinimum (a b : ℝ) (h : b ≤ a) :
    ∃ q : ℝ, b ≤ q ∧ ∀ x : ℝ, b ≤ x → (q-a)^2 ≤ (x-a)^2 := by
  -- search

theorem dual (a b : ℝ) (h : a ≤ b) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ x : ℝ, (b-a)^2 ≤ (x-a)^2 + p*(b-x) := by
  -- search

theorem contraction (x b : ℝ) (h : b ≤ x) :
    b ≤ (x+b)/2 ∧ ((x+b)/2-b)^2 = (x-b)^2/4 := by
  -- search

theorem errorLaw (e : ℕ → ℝ) (step : ∀ i, e (i+1) = e i / 4) (k : ℕ) :
    e k = (1/4 : ℝ)^k * e 0 := by
  induction k with
  | zero => simp
  | succ i ih => rw [step, ih, pow_succ]; ring

theorem converges (e : ℕ → ℝ) (step : ∀ i, e (i+1) = e i / 4) :
    Tendsto e atTop (𝓝 0) := by
  conv => arg 1; rw [show e = _ from funext (errorLaw e step)]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_const (e 0)

theorem stopGap (a b x t : ℝ) (h : a ≤ b) (hx : b ≤ x) (ht : x-b ≤ t) :
    (x-a)^2 - (b-a)^2 ≤ t*(t+2*(b-a)) := by
  -- search

theorem lostConvexity : -((2 : ℝ)-0)^2 < -(1-0)^2 := by
  -- search

-- Stochastic. Three times expected cost, with masses 1/3 and 2/3.
-- Shortages are filled after revelation. Both branches share q.
theorem mass (p q : ℚ) (hp : p = 1/3) (hq : q = 2/3) :
    0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 := by
  -- search

theorem direct (d h : ℤ) (hd : 0 ≤ d) (hh : d ≤ h) :
    ∃ q : ℤ, 0 ≤ q ∧ ∀ y : ℤ, 0 ≤ y →
      9*q + 4*max 0 (d-q) + 8*max 0 (h-q) ≤
      9*y + 4*max 0 (d-y) + 8*max 0 (h-y) := by
  -- search

theorem recourse (q d : ℤ) :
    ∃ r : ℤ, 0 ≤ r ∧ d ≤ q+r ∧ ∀ s : ℤ, 0 ≤ s → d ≤ q+s → 4*r ≤ 4*s := by
  -- search

theorem masterCut (d h y u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (lo : d ≤ y+u) (hi : h ≤ y+v) : 9*d + 8*(h-d) ≤ 9*y + 4*u + 8*v := by
  -- search

theorem tightCut (d h : ℤ) (hh : d ≤ h) :
    9*d + 4*max 0 (d-d) + 8*max 0 (h-d) = 9*d + 8*(h-d) := by
  -- search

theorem changedMass (d h : ℤ) (hh : d < h) : 36*h < 36*d + 44*(h-d) := by
  -- search

theorem revisedLaw (d h : ℤ) (hd : 0 ≤ d) (hh : d ≤ h) :
    ∃ q : ℤ, 0 ≤ q ∧ ∀ y : ℤ, 0 ≤ y →
      36*q + 4*max 0 (d-q) + 44*max 0 (h-q) ≤
      36*y + 4*max 0 (d-y) + 44*max 0 (h-y) := by
  -- search

theorem foreknowledge (d h : ℤ) (hh : d < h) : 3*d + 6*h < 9*d + 8*(h-d) := by
  -- search

-- Online. At time n a courier at q learns the destination in [0,2n].
-- Speed one, deadline 2n. Even a clairvoyant courier cannot finish before n.
theorem dispatch (n : ℤ) (hn : 0 ≤ n) :
    ∃ q : ℤ, 0 ≤ q ∧ q ≤ 2*n ∧ ∀ x : ℤ, 0 ≤ x → x ≤ 2*n →
      n + max (x-q) (q-x) ≤ 2*n := by
  -- search

theorem committedPrefix (n p t : ℤ) (ht : 0 ≤ t) (hn : t ≤ n)
    (left : t ≤ p) (right : p ≤ 2*n-t) :
    ∃ q : ℤ, max (q-p) (p-q) ≤ n-t ∧ ∀ z : ℤ, 0 ≤ z → z ≤ 2*n →
      n + max (z-q) (q-z) ≤ 2*n := by
  -- search

theorem deadlineSharp (n q : ℤ) (hn : 0 < n) :
    2*n ≤ n + max (2*n-q) q := by
  -- search

theorem usesFuture (n : ℤ) (hn : 0 < n) : ∀ q : ℤ, q = 0 → q ≠ 2*n := by
  -- search

-- Two suppliers, split n units. Interior allocations pay a one-unit surcharge.
def charge (n i : ℤ) := 2*(n-i) + if i = 0 ∨ i = n then 0 else 1

theorem efficientSplit (n i j : ℤ) (hi : 0 ≤ i) (hi' : i ≤ n) (hj : 0 ≤ j)
    (hj' : j ≤ n) (cost : 2*j ≤ 2*i) (fuel : charge n j ≤ charge n i) : j = i := by
  -- search

theorem sweep (n k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ n) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧ 2*i ≤ 2*k ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ n → 2*j ≤ 2*k → charge n i ≤ charge n j := by
  -- search

theorem unsupported (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    b * charge 2 0 < 2*a + b * charge 2 1 ∨
    4*a + b * charge 2 2 < 2*a + b * charge 2 1 := by
  -- search

-- Dynamic programming. Orders and demands are nonnegative by construction.
def balance (s : ℕ) (events : List (ℕ × ℕ)) : ℕ :=
  events.foldl (fun stock e => stock + e.1 - e.2) s

theorem sufficient (s t : ℕ) (xs ys rest : List (ℕ × ℕ))
    (same : balance s xs = balance t ys) :
    balance s (xs ++ rest) = balance t (ys ++ rest) := by
  simp only [balance, List.foldl_append] at *
  rw [same]

theorem replenish (s d : ℕ) :
    ∃ q : ℕ, d ≤ s+q ∧ ∀ r : ℕ, d ≤ s+r → q ≤ r := by
  -- search

theorem inventoryValue (s total : ℕ) (ds : List ℕ) (h : total = ds.sum) :
    ∃ q : ℕ, ds.sum ≤ s+q ∧ ∀ orders : List ℕ, ds.sum ≤ s+orders.sum → q ≤ orders.sum := by
  -- search

-- Every admissible policy has to satisfy the one-step Bellman inequality.
-- The greedy order attains equality at every suffix, including zero stock.
theorem bellmanStep (s d future r : ℕ) (ok : d ≤ s+r) :
    d + future - s ≤ r + (future - (s+r-d)) ∧
    d ≤ s + (d-s) ∧
    (d-s) + (future - (s+(d-s)-d)) = d + future - s := by
  -- search

def fulfills : ℕ → List ℕ → List ℕ → Prop
  | _, [], [] => True
  | s, d :: ds, r :: rs => d ≤ s+r ∧ fulfills (s+r-d) ds rs
  | _, _, _ => False

def recoverOrders : ℕ → List ℕ → List ℕ
  | _, [] => []
  | s, d :: ds => (d-s) :: recoverOrders (s+(d-s)-d) ds

theorem optimalOrders (s : ℕ) (ds : List ℕ) :
    fulfills s ds (recoverOrders s ds) ∧ (recoverOrders s ds).sum = ds.sum - s ∧
    ∀ rs, fulfills s ds rs → ds.sum - s ≤ rs.sum := by
  induction ds generalizing s with
  | nil => simp [fulfills, recoverOrders]
  | cons d ds ih =>
    have step := bellmanStep s d ds.sum d (by omega)
    have tail := ih (s+(d-s)-d)
    simp only [recoverOrders, fulfills, List.sum_cons]
    refine ⟨⟨step.2.1, tail.1⟩, ?_, ?_⟩
    · rw [tail.2.1]; exact step.2.2
    · rintro (_|⟨r,rs⟩) h
      · contradiction
      · obtain ⟨ok, rest⟩ := h
        exact (bellmanStep s d ds.sum r ok).1.trans
          (Nat.add_le_add (le_refl r) ((ih _).2.2 rs rest))

theorem lostStock : balance 0 [(0,1)] ≠ balance 2 [(0,1)] := by
  -- search

-- Decomposition. Ordered stops on a fixed timetable, optional service with
-- zero dwell. Each edge offers a bypass and a feasible service or bypass.
abbrev Edge := ℤ × ℤ

def window (arrival deadline cost price : ℤ) : Edge :=
  (0, if arrival ≤ deadline then cost-price else 0)

theorem edgeBound (a b : ℤ) :
    ∃ z : ℤ, (z = a ∨ z = b) ∧ z ≤ a ∧ z ≤ b := by
  -- search

def price (xs : List Edge) := xs.foldl (fun s e => s + min e.1 e.2) 0

def route : List Edge → ℤ → Prop
  | [], z => z = 0
  | e :: es, z => route es (z-e.1) ∨ route es (z-e.2)

theorem accumulate (xs : List Edge) (s : ℤ) :
    xs.foldl (fun v e => v + min e.1 e.2) s = s + price xs := by
  induction xs generalizing s with
  | nil => simp [price]
  | cons e es ih =>
    unfold price
    simp only [List.foldl_cons]
    rw [ih (s + _), ih (0 + _)]
    omega

theorem pricing (xs : List Edge) :
    route xs (price xs) ∧ ∀ z, route xs z → price xs ≤ z := by
  induction xs with
  | nil => simp [price, route]
  | cons e es ih =>
    have step : price (e :: es) = min e.1 e.2 + price es := by
      unfold price
      simp only [List.foldl_cons, zero_add]
      exact accumulate es _
    rw [step]
    simp only [route]
    constructor
    · cases le_total e.1 e.2 with
      | inl h => left; simpa [min_eq_left h] using ih.1
      | inr h => right; simpa [min_eq_right h] using ih.1
    · rintro z (h|h)
      · have := ih.2 _ h; omega
      · have := ih.2 _ h; omega

theorem noImprovement (xs : List Edge) (fixed : ℤ) (h : 0 ≤ fixed + price xs)
    (z : ℤ) (hz : route xs z) : 0 ≤ fixed + z := by
  have := (pricing xs).2 z hz
  omega

theorem missedVisit : price [window 3 3 1 5] < 0 ∧ price [window 4 3 1 5] = 0 := by
  -- search

-- The original recurrence compares complete prefix costs. The reformulation
-- compares increments. Two independent blocks can also be priced separately.
def original (xs : List Edge) := xs.foldl (fun s e => min (s+e.1) (s+e.2)) 0

theorem originalCost (xs : List Edge) : original xs = price xs := by
  have eq : (fun (s : ℤ) (e : Edge) => min (s+e.1) (s+e.2)) =
      (fun s e => s + min e.1 e.2) := by
    funext s e
    omega
  unfold original price
  rw [eq]

theorem combine (xs ys : List Edge) : price (xs ++ ys) = price xs + price ys := by
  unfold price
  rw [List.foldl_append]
  exact accumulate ys _

theorem splitCost (xs : List Edge) (k : ℕ) :
    price (xs.take k) + price (xs.drop k) = price xs := by
  rw [← combine, List.take_append_drop]

-- Synthetic throughput observations only. No evaluated result is a proof.
@[noinline] def stops (n : ℕ) : List Edge :=
  (List.range n).map fun (i : ℕ) =>
    window (i : ℤ) ((i : ℤ) - (i : ℤ) % 2) (i % 17 : ℕ) (i % 23 : ℕ)

def observe (n : ℕ) (label : String) (solve : List Edge → ℤ) : IO Unit := do
  let start ← IO.monoNanosNow
  let input := stops n
  let built ← IO.monoNanosNow
  let cost := solve input
  let finish ← IO.monoNanosNow
  IO.println s!"SCALE {n} {label} {cost} {built-start} {finish-built}"

def experiment (n : ℕ) : IO Unit := do
  observe n "original" original
  observe n "increment" price
  observe n "blocks" (fun xs => price (xs.take (n/2)) + price (xs.drop (n/2)))
