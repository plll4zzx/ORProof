import Std

/- A flat, row-major array. The kernel is allowed to inspect only the preceding
   row, and only within its declared extent. No assumption about the order
   in which the kernel visits that row, or about the contents of unused cells. -/
namespace ORProof.TableLoop

abbrev Memory (α : Type) := Nat → α
abbrev Kernel (α : Type) := Nat → Nat → Memory α → α

variable {α : Type} {width n i c : Nat} {f : Kernel α} {zero : α}

def row (width : Nat) (a : Memory α) (i : Nat) : Memory α :=
  fun j => a (i * width + j)

def Local (width : Nat) (f : Kernel α) : Prop :=
  ∀ i c, c < width → ∀ u v, (∀ j, j < width → u j = v j) → f i c u = f i c v

/-- The inner loop reads the current store before overwriting one cell. -/
def sweep (width : Nat) (f : Kernel α) (i : Nat) (a : Memory α) : Nat → Memory α
  | 0 => a
  | k+1 =>
    let prev := sweep width f i a k
    let entry := f i k (row width prev i)
    fun j => if j = i * width + k + width then entry else prev j

/-- The outer loop starts with a constant row and performs n complete sweeps. -/
def fill (width : Nat) (f : Kernel α) (zero : α) : Nat → Memory α
  | 0 => fun _ => zero
  | i+1 => sweep width f i (fill width f zero i) width

structure Spec (width n : Nat) (f : Kernel α) (zero : α) (a : Nat → Memory α) : Prop where
  init : ∀ c, c < width → a 0 c = zero
  next : ∀ i c, i < n → c < width → a (i+1) c = f i c (a i)

theorem addresses (hi : i < n) (hc : c < width) :
    i * width + c < (i+1) * width ∧
    i * width + c + width = (i+1) * width + c ∧
    i * width + c + width < (n+1) * width := by
  have h := Nat.mul_le_mul_right width hi
  rw [Nat.succ_mul] at h
  simp only [Nat.succ_mul]
  omega

theorem unchanged (a : Memory α) (k j : Nat) (hj : j < (i+1)*width) :
    sweep width f i a k j = a j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at hj
    simp only [sweep]
    rw [if_neg (by omega), ih]

theorem written (loc : Local width f) (a : Memory α) (k : Nat) (hk : k ≤ width) (hc : c < k) :
    row width (sweep width f i a k) (i+1) c = f i c (row width a i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : c = k
    · subst c
      unfold row
      simp only [sweep]
      rw [if_pos (by rw [Nat.succ_mul]; omega)]
      apply loc i k hk
      intro j hj
      exact unchanged a k _ (by rw [Nat.succ_mul]; omega)
    · unfold row
      simp only [sweep]
      rw [if_neg (by rw [Nat.succ_mul]; omega)]
      exact ih (by omega) (by omega)

theorem computed (loc : Local width f) (n : Nat) (zero : α) :
    Spec width n f zero (row width (fill width f zero n)) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => rfl, fun _ _ h _ => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have old : ∀ i, i ≤ n → ∀ c, c < width →
        row width (fill width f zero (n+1)) i c = row width (fill width f zero n) i c := by
      intro i hi c hc
      have h := Nat.mul_le_mul_right width hi
      rw [fill]
      exact unchanged _ _ _ (by rw [Nat.succ_mul]; omega)
    constructor
    · intro c hc
      rw [old 0 (Nat.zero_le _) c hc, ih.init c hc]
    · intro i c hi hc
      have same := loc i c hc _ _ (old i (by omega))
      rw [same]
      by_cases e : i = n
      · subst i
        rw [fill]
        exact written loc _ _ (Nat.le_refl _) hc
      · rw [old (i+1) (by omega) c hc, ih.next i c (by omega) hc]

theorem unique {a b : Nat → Memory α} (loc : Local width f)
    (ha : Spec width n f zero a) (hb : Spec width n f zero b)
    (hi : i ≤ n) (hc : c < width) : a i c = b i c := by
  induction i generalizing c with
  | zero => rw [ha.init c hc, hb.init c hc]
  | succ i ih =>
    rw [ha.next i c hi hc, hb.next i c hi hc]
    exact loc i c hc _ _ (fun j hj => ih (by omega) hj)

/-- The observations cover every write in order, including repeated values.
    Each value is computed from the store just before that operation. -/
def WriteTrace (width n : Nat) (f : Kernel α) (zero : α) (events : List (Nat × α)) : Prop :=
  events.length = n*width ∧
  ∀ i c, i < n → c < width →
    let before := sweep width f i (fill width f zero i) c
    events[i*width+c]? = some (i*width+c+width, f i c (row width before i))

theorem checkedWrites {a : Nat → Memory α} {events : List (Nat × α)}
    (loc : Local width f) (spec : Spec width n f zero a)
    (count : events.length = n*width)
    (record : ∀ i c, i < n → c < width →
      events[i*width+c]? = some (i*width+c+width, a (i+1) c)) :
    WriteTrace width n f zero events := by
  refine ⟨count, ?_⟩
  intro i c hi hc
  rw [record i c hi hc, spec.next i c hi hc]
  have prior := computed loc i zero
  have agree : ∀ j, j < width →
      a i j = row width (sweep width f i (fill width f zero i) c) i j := by
    intro j hj
    have restricted : Spec width i f zero a :=
      ⟨spec.init, fun l k hl hk => spec.next l k (by omega) hk⟩
    rw [unique loc restricted prior (Nat.le_refl i) hj]
    exact (unchanged (i := i) (width := width) (f := f) (fill width f zero i)
      c (i*width+j) (by rw [Nat.succ_mul]; omega)).symm
  rw [loc i c hc _ _ agree]

/-- Every position in the observation list has one row-major address. -/
theorem covered {events : List (Nat × α)} (trace : WriteTrace width n f zero events)
    (k : Nat) (hk : k < events.length) :
    ∃ i c, i < n ∧ c < width ∧ k = i*width+c ∧
      events[k]? = some (k+width, f i c (row width (sweep width f i (fill width f zero i) c) i)) := by
  rw [trace.1] at hk
  have pos : width > 0 := by
    by_cases h : width = 0
    · simp [h] at hk
    · omega
  have hi := (Nat.div_lt_iff_lt_mul pos).mpr hk
  have hc := Nat.mod_lt k pos
  have addr : k / width * width + k % width = k := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k width
  refine ⟨_, _, hi, hc, addr.symm, ?_⟩
  have step := trace.2 _ _ hi hc
  rw [addr] at step
  exact step

/-- Descending loop with the rank equal to the number of pending decisions. -/
def descend {S : Type} (step : Nat → S → S) : Nat → S → S
  | 0, s => s
  | k+1, s => descend step k (step k s)

theorem complete {S : Type} {step : Nat → S → S} {inv : Nat → S → Prop}
    (preserve : ∀ k s, inv (k+1) s → inv k (step k s)) (n : Nat) (initial : S)
    (start : inv n initial) : inv 0 (descend step n initial) := by
  induction n generalizing initial with
  | zero => exact start
  | succ n ih => exact ih _ (preserve n _ start)

end ORProof.TableLoop
