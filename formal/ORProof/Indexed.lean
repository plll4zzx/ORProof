import ORProof.Loop

/- Indexing uses total functions; length and definedness are separate obligations.
   Only indices below the declared length have semantic significance. -/
namespace ORProof.Indexed

abbrev Vec := Nat → Nat

def put (v : Vec) (i x : Nat) : Vec := fun j => if j = i then x else v j

def sumN : Nat → Vec → Nat
  | 0, _ => 0
  | n+1, v => sumN n v + v n

def peak : Nat → Vec → Nat
  | 0, _ => 0
  | n+1, v => max (peak n v) (v n)

variable {n : Nat} {v w : Vec}

theorem sumCongr (h : ∀ j, j < n → v j = w j) : sumN n v = sumN n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, sumN, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumMono (h : ∀ j, j < n → v j ≤ w j) : sumN n v ≤ sumN n w := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem sumAdd (n : Nat) (v w : Vec) :
    sumN n (fun j => v j + w j) = sumN n v + sumN n w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

theorem sumZero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem sumOne (i x : Nat) (hi : i < n) :
    sumN n (fun j => if j = i then x else 0) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    by_cases eq : n = i
    · rw [sumCongr (w := fun _ => 0) (fun j hj => if_neg (by omega)), sumZero, if_pos eq]
      omega
    · rw [if_neg eq, ih (by omega), Nat.add_zero]

theorem lePeak {j : Nat} (hj : j < n) : v j ≤ peak n v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    by_cases eq : j = n
    · rw [eq]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem peakLe (b : Nat) (h : ∀ j, j < n → v j ≤ b) : peak n v ≤ b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [peak]
    exact Nat.max_le.mpr ⟨ih (fun j hj => h j (by omega)), h n (by omega)⟩

/-- Move one index to the front, retaining the order of all other indices. -/
def front (f i : Nat) := if i = 0 then f else if i ≤ f then i - 1 else i
def position (f j : Nat) := if j = f then 0 else if j < f then j + 1 else j

theorem frontPosition (f j : Nat) : front f (position f j) = j := by
  unfold front position
  repeat' first | omega | split

theorem positionFront (f i : Nat) : position f (front f i) = i := by
  unfold front position
  repeat' first | omega | split

theorem frontLt {f i : Nat} (hf : f < n) (hi : i < n) : front f i < n := by
  unfold front
  repeat' first | omega | split

theorem positionLt {f j : Nat} (hf : f < n) (hj : j < n) : position f j < n := by
  unfold position
  repeat' first | omega | split

theorem permutation {f : Nat} (hf : f < n) :
    (∀ i, i < n → front f i < n ∧ position f (front f i) = i) ∧
    (∀ j, j < n → position f j < n ∧ front f (position f j) = j) :=
  ⟨fun i hi => ⟨frontLt hf hi, positionFront f i⟩,
   fun j hj => ⟨positionLt hf hj, frontPosition f j⟩⟩

end ORProof.Indexed
