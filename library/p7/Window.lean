import ORProof.Indexed
import ORProof.Audit

namespace Window
open ORProof.Indexed

theorem swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumN n (fun i => sumN m (f i)) = sumN m (fun t => sumN n (fun i => f i t)) := by
  induction n with
  | zero => simp [sumN, sumZero]
  | succ n ih => rw [sumN, ih]; simp only [sumN, sumAdd]

def busy (s len t : Nat) := if s ≤ t ∧ t < s + len then 1 else 0

theorem count (s len h : Nat) :
    sumN h (busy s len) = min len (h - s) := by
  induction h with
  | zero => simp [sumN]
  | succ h ih =>
    rw [sumN, ih]
    unfold busy
    split <;> omega

theorem single {n t : Nat} (s len : Vec)
    (sep : ∀ i j, i < n → j < n → i ≠ j →
      s i + len i ≤ s j ∨ s j + len j ≤ s i) :
    sumN n (fun i => busy (s i) (len i) t) ≤ 1 := by
  by_cases h : ∃ i, i < n ∧ s i ≤ t ∧ t < s i + len i
  · obtain ⟨i,hi,l,r⟩ := h
    have eq : ∀ j, j < n → busy (s j) (len j) t = (if j = i then 1 else 0) := by
      intro j hj
      by_cases same : j = i
      · subst j; simp [busy,l,r]
      have a := sep j i hj hi same
      unfold busy
      split <;> omega
    rw [sumCongr (w := fun j => if j = i then 1 else 0) eq, sumOne i 1 hi]
    exact Nat.le_refl _
  · have none : ∀ j, j < n → busy (s j) (len j) t = 0 := by
      intro j hj
      exact if_neg (fun z => h ⟨j,hj,z⟩)
    rw [sumCongr (w := fun _ => 0) none, sumZero]
    omega

/-- The order on a machine is free. Every nonempty subset must fit
    between its common release and the time reserved for its tails. -/
theorem capacity (n a b T : Nat) (s len : Vec) (nonempty : 0 < n)
    (inside : ∀ i, i < n → a ≤ s i ∧ s i + len i + b ≤ T)
    (sep : ∀ i j, i < n → j < n → i ≠ j →
      s i + len i ≤ s j ∨ s j + len j ≤ s i) :
    a + sumN n len + b ≤ T := by
  let L := T - a - b
  let u := fun i => s i - a
  have apart : ∀ i j, i < n → j < n → i ≠ j →
      u i + len i ≤ u j ∨ u j + len j ≤ u i := by
    intro i j hi hj ne
    have first := inside i hi
    have second := inside j hj
    have either := sep i j hi hj ne
    unfold u
    omega
  have one : ∀ k, sumN k (fun _ => 1) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [sumN, ih]
  have same : ∀ i, i < n → len i = sumN L (busy (u i) (len i)) := by
    intro i hi
    have t := inside i hi
    rw [count]
    unfold L u
    omega
  rw [sumCongr (w := fun i => sumN L (busy (u i) (len i))) same,
      swap n L (fun i => busy (u i) (len i))]
  have aux := sumMono (n := L) (v := fun t => sumN n (fun i => busy (u i) (len i) t))
    (w := fun _ => 1) (fun _ _ => single u len apart)
  rw [one] at aux
  have h := inside 0 nonempty
  unfold L at *
  omega

run_cmd ORProof.audit `Window.capacity
end Window
