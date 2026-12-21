import ORProof.Audit

namespace ORProof.Finite

/-- A failed search yields the length of the dense value vector, never a
    default element. The order of the entries is supplied by the caller. -/
def slot (key : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => if key == k then 0 else 1 + slot key ks

theorem readSlot {α : Type} (key : Nat) (entries : List (Nat × α)) :
    (entries.map Prod.snd)[slot key (entries.map Prod.fst)]? = entries.lookup key := by
  induction entries with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨k, v⟩ := pair
    by_cases h : key = k
    · simp [h, slot]
    · have ne : (key == k) = false := by simp [h]
      simp [slot, ne, List.lookup_cons, Nat.add_comm 1, ih]

theorem missingSlot (key : Nat) (keys : List Nat) (h : key ∉ keys) :
    slot key keys = keys.length := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp at h
    simp [slot, h.1, ih h.2, Nat.add_comm]

/-- Parentheses may change when the expansion is balanced. Leaf order may not. -/
inductive Group (α : Type) where
  | empty
  | leaf (x : α)
  | join (l r : Group α)

variable {α : Type}

def leaves : Group α → List α
  | .empty => []
  | .leaf x => [x]
  | .join l r => leaves l ++ leaves r

def reduce (op : α → α → α) (unit : α) : Group α → α
  | .empty => unit
  | .leaf x => x
  | .join l r => op (reduce op unit l) (reduce op unit r)

theorem orderedReduce (op : α → α → α) (unit : α)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (left : ∀ x, op unit x = x) (right : ∀ x, op x unit = x)
    (t : Group α) : reduce op unit t = (leaves t).foldr op unit := by
  have append (xs : List α) (y : α) :
      op (xs.foldr op unit) y = xs.foldr op y := by
    induction xs with
    | nil => exact left y
    | cons x xs ih => simp [assoc, ih]
  induction t with
  | empty => rfl
  | leaf x => exact (right x).symm
  | join l r hl hr => simp [reduce, leaves, hl, hr, append]

/-- None denotes an undefined expression. A decisive left operand skips the right. -/
def short (stop : Bool) : Option Bool → Option Bool → Option Bool
  | none, _ => none
  | some x, y => if x = stop then some stop else y

theorem quantified (stop : Bool) (t : Group (Option Bool)) :
    reduce (short stop) (some (!stop)) t = (leaves t).foldr (short stop) (some (!stop)) := by
  apply orderedReduce
  · intro x y z
    cases x with
    | none => rfl
    | some x => by_cases h : x = stop <;> simp [short, h]
  · intro x
    cases stop <;> rfl
  · intro x
    cases x with
    | none => rfl
    | some x => cases x <;> cases stop <;> rfl

def strict (op : α → α → α) (x y : Option α) : Option α := do
  return op (← x) (← y)

theorem arithmetic (op : α → α → α) (unit : α)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (left : ∀ x, op unit x = x) (right : ∀ x, op x unit = x)
    (t : Group (Option α)) :
    reduce (strict op) (some unit) t = (leaves t).foldr (strict op) (some unit) := by
  apply orderedReduce
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [strict, assoc]
  · intro x
    cases x <;> simp [strict, left]
  · intro x
    cases x <;> simp [strict, right]

/-- Penalize every nonmatching key by at least the length of the table. -/
def candidate (n i key k : Nat) : Int :=
  (i : Int) + n * max ((key : Int) - k) ((k : Int) - key)

def scan (n key i : Nat) : List Nat → Int
  | [] => n
  | k :: ks => min (candidate n i key k) (scan n key (i+1) ks)

theorem slotLe (key : Nat) (keys : List Nat) : slot key keys ≤ keys.length := by
  induction keys with
  | nil => simp [slot]
  | cons k ks ih =>
    simp only [slot, List.length_cons]
    split <;> omega

theorem scanSlot (n key i : Nat) (keys : List Nat) (h : i + keys.length = n) :
    scan n key i keys = (i : Int) + slot key keys := by
  induction keys generalizing i with
  | nil => simp [scan, slot] at *; omega
  | cons k ks ih =>
    simp only [List.length_cons] at h
    rw [scan, ih (i+1) (by omega)]
    have le := slotLe key ks
    by_cases e : key = k
    · simp [candidate, slot, e]; omega
    · have ne : (key == k) = false := by simp [e]
      have pos : 1 ≤ max ((key : Int) - k) ((k : Int) - key) := by omega
      have bound := Int.mul_le_mul_of_nonneg_left pos (Int.ofNat_nonneg n)
      simp [candidate, slot, ne]
      omega

def candidates (n key i : Nat) : List Nat → List Int
  | [] => []
  | k :: ks => candidate n i key k :: candidates n key (i+1) ks

theorem scanFold (n key i : Nat) (keys : List Nat) :
    (candidates n key i keys).foldr min (n : Int) = scan n key i keys := by
  induction keys generalizing i with
  | nil => rfl
  | cons k ks ih => simp [scan, candidates, ih]

theorem cappedMinimum (n : Int) (t : Group Int) :
    min n (reduce min n t) = (leaves t).foldr min n := by
  have cap (xs : List Int) : xs.foldr min n ≤ n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp; omega
  have append (xs ys : List Int) :
      (xs ++ ys).foldr min n = min (xs.foldr min n) (ys.foldr min n) := by
    induction xs with
    | nil => have le := cap ys; simp; omega
    | cons x xs ih => simp [ih]
  induction t with
  | empty => simp [reduce, leaves]
  | leaf x => simp [reduce, leaves]; omega
  | join l r hl hr =>
    rw [leaves, append, ← hl, ← hr, reduce]
    omega

theorem groupedSlot (n key : Nat) (keys : List Nat) (t : Group Int)
    (h : keys.length = n) (order : leaves t = candidates n key 0 keys) :
    min (n : Int) (reduce min n t) = (slot key keys : Int) := by
  rw [cappedMinimum, order, scanFold, scanSlot _ _ _ _ (by omega)]
  simp

theorem dynamicRead {α : Type} (key : Nat) (entries : List (Nat × α)) (t : Group Int)
    (h : leaves t = candidates entries.length key 0 (entries.map Prod.fst)) :
    (entries.map Prod.snd)[(min (entries.length : Int) (reduce min entries.length t)).toNat]? =
      entries.lookup key := by
  rw [groupedSlot _ key _ _ (by simp) h]
  simpa using readSlot key entries

theorem dynamicHas (key : Nat) (keys : List Nat) (t : Group Int)
    (h : leaves t = candidates keys.length key 0 keys) :
    min (keys.length : Int) (reduce min keys.length t) < keys.length ↔ key ∈ keys := by
  rw [groupedSlot _ key keys _ rfl h]
  clear h t
  induction keys with
  | nil => simp [slot]
  | cons k ks ih =>
    by_cases e : key = k
    · simp [slot, e]
    · simp [slot, e, ← ih, Nat.add_comm 1]

end ORProof.Finite
