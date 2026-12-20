/- Import after VectorGoal for the weighted problem. Monetary quantities and
   fractional coordinates are represented by integer numerators. -/
namespace Weighted
open VectorGoal ORProof.Indexed
abbrev QVec := Nat → Int

theorem congrI {n : Nat} {f g : QVec} (h : ∀ i, i < n → f i = g i) :
    sumI n f = sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumI, sumI, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem monoI {n : Nat} {f g : QVec} (h : ∀ i, i < n → f i ≤ g i) :
    sumI n f ≤ sumI n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem zeroI (n : Nat) : sumI n (fun _ => 0) = 0 := by
  induction n <;> simp_all [sumI]

theorem plus (n : Nat) (f g : QVec) :
    sumI n (fun i => f i + g i) = sumI n f + sumI n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI, ih]; omega

theorem scaleI (n : Nat) (f : QVec) (x : Int) :
    sumI n (fun i => f i * x) = sumI n f * x := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI, ih, Int.add_mul]

theorem single {n j : Nat} (x : Int) (hj : j < n) :
    sumI n (fun i => if i = j then x else 0) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumI]
    by_cases h : n = j
    · rw [congrI (g := fun _ => 0) (fun i hi => if_neg (by omega)), zeroI, if_pos h]
      omega
    · rw [if_neg h, ih (by omega), Int.add_zero]

theorem swap (n m : Nat) (f : Nat → Nat → Int) :
    sumI n (fun i => sumI m (f i)) = sumI m (fun j => sumI n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumI, zeroI]
  | succ n ih => rw [sumI, ih]; simp only [sumI, plus]

variable (p : Inputs)

theorem endpoints (h : validInput p) {e : Nat} (he : e < p.i0) :
    p.i2 e < p.i3 e ∧ p.i3 e < p.i1 := by
  have a := h.2.2.1 e he
  have b := h.2.2.2.1 e he
  omega

theorem weight (h : validInput p) {i : Nat} (hi : i < p.i1) : 0 ≤ p.i4 i := by
  have t := h.2.1 i hi
  omega

def charge (z : QVec) (i : Nat) : Int :=
  sumI p.i0 fun e =>
    (if i = p.i2 e then z e else 0) + (if i = p.i3 e then z e else 0)

def dual (z : QVec) := (∀ e, e < p.i0 → 0 ≤ z e) ∧
  ∀ i, i < p.i1 → charge p z i ≤ p.i4 i

theorem endpointSum (x : QVec) (c : Int) {j : Nat} (hj : j < p.i1) :
    sumI p.i1 (fun i => (if i = j then c else 0) * x i) = c * x j := by
  rw [congrI (g := fun i => if i = j then c * x j else 0) ?_, single _ hj]
  intro i _
  by_cases a : i = j <;> simp [a]

theorem countBoth (h : validInput p) (z x : QVec) :
    sumI p.i1 (fun i => charge p z i * x i) =
    sumI p.i0 (fun e => z e * (x (p.i2 e) + x (p.i3 e))) := by
  let f := fun i e => ((if i = p.i2 e then z e else 0) +
    (if i = p.i3 e then z e else 0)) * x i
  have eq : ∀ i, charge p z i * x i = sumI p.i0 (f i) := by
    intro i
    unfold charge f
    rw [scaleI]
  rw [congrI (g := fun i => sumI p.i0 (f i)) (fun i _ => eq i), swap]
  apply congrI
  intro e he
  obtain ⟨a,b⟩ := endpoints p h he
  simp only [f, Int.add_mul, plus, endpointSum p x _ (Nat.lt_trans a b),
             endpointSum p x _ b, Int.mul_add]

def value (x : QVec) := sumI p.i1 fun i => p.i4 i * x i

theorem lower (h : validInput p) (z x : QVec) (d : Int) (hz : dual p z)
    (hx : ∀ i, i < p.i1 → 0 ≤ x i)
    (cover : ∀ e, e < p.i0 → d ≤ x (p.i2 e) + x (p.i3 e)) :
    sumI p.i0 z * d ≤ value p x := by
  rw [← scaleI]
  apply Int.le_trans _ (monoI (f := fun i => charge p z i * x i)
    (g := fun i => p.i4 i * x i) (fun i hi => Int.mul_le_mul_of_nonneg_right (hz.2 i hi) (hx i hi)))
  rw [countBoth p h]
  exact monoI (fun e he => Int.mul_le_mul_of_nonneg_left (cover e he) (hz.1 e he))

theorem original (h : validInput p) (z : QVec) (hz : dual p z) (x : Vec) (hx : feasible p x) :
    sumI p.i0 z ≤ cost p x := by
  have l := lower p h z (fun i => x i) 1 hz (fun _ _ => Int.ofNat_nonneg _)
    (fun e he => by have t := hx.2 e he; dsimp; omega)
  rw [Int.mul_one] at l
  exact l

theorem nonneg (h : validInput p) (x : Vec) : 0 ≤ cost p x := by
  rw [← zeroI p.i1]
  exact monoI (g := fun i => p.i4 i * (x i : Int))
    (fun i hi => Int.mul_nonneg (weight p h hi) (by omega))

end Weighted
