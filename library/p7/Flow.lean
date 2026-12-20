/- Exact integral transshipment, with arbitrary signed prices and nonzero lower
   capacities. Positive supply is net outflow. Vertices outside the supply list
   have zero supply. Different parallel arcs have distinct list positions. -/
namespace Flow

structure Arc where
  src : Nat
  dst : Nat
  lo : Int
  hi : Int
  cost : Int

abbrev Vec := List Int
abbrev Price := Nat → Int

def adjust : Vec → Nat → Int → Vec
  | [], 0, d => [d]
  | b :: bs, 0, d => (b + d) :: bs
  | [], i+1, d => 0 :: adjust [] i d
  | b :: bs, i+1, d => b :: adjust bs i d

def dot : Vec → Price → Int
  | [], _ => 0
  | b :: bs, p => b * p 0 + dot bs (fun i => p (i+1))

theorem adjust_dot (s : Vec) (i : Nat) (d : Int) (p : Price) :
    dot (adjust s i d) p = dot s p + d * p i := by
  induction i generalizing s p with
  | zero => cases s <;> simp [dot, adjust, Int.add_mul] <;> omega
  | succ i ih =>
    cases s <;> simp only [adjust, dot, ih] <;> omega

def Arc.diff (a : Arc) (p : Price) := p a.src - p a.dst
def reduced (p : Price) (a : Arc) := a.cost + a.diff p

def move (s : Vec) (a : Arc) (x : Int) : Vec :=
  if x = 0 then s else adjust (adjust s a.src (-x)) a.dst x

theorem move_dot (s : Vec) (a : Arc) (x : Int) (p : Price) :
    dot (move s a x) p = dot s p - x * a.diff p := by
  by_cases h : x = 0
  · simp [h, move]
  simp only [move, if_neg h, adjust_dot, Arc.diff, Int.neg_mul, Int.mul_sub]
  omega

def boxed : List Arc → Vec → Bool
  | [], [] => true
  | a :: rest, x :: xs => decide (a.lo ≤ x ∧ x ≤ a.hi) && boxed rest xs
  | _, _ => false

def settle : List Arc → Vec → Vec → Vec
  | a :: rest, x :: xs, s => settle rest xs (move s a x)
  | _, _, s => s

def total (f : Arc → Int) : List Arc → Vec → Int
  | a :: rest, x :: xs => x * f a + total f rest xs
  | _, _ => 0

def feasible (as : List Arc) (s xs : Vec) : Bool :=
  boxed as xs && (settle as xs s).all (fun x => x == 0)

theorem dot_zero (s : Vec) (h : s.all (fun x => x == 0) = true) (p : Price) :
    dot s p = 0 := by
  induction s generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [dot, h.1, ih h.2]

theorem balance (as : List Arc) (s xs : Vec) (p : Price) :
    dot (settle as xs s) p + total (fun a => a.diff p) as xs = dot s p := by
  induction as generalizing s xs with
  | nil => simp [settle, total]
  | cons a rest ih =>
    cases xs with
    | nil => simp [settle, total]
    | cons x xs =>
      have e := ih (move s a x) xs
      rw [move_dot] at e
      simp only [settle, total]
      omega

theorem conservation (as : List Arc) (s xs : Vec) (h : feasible as s xs = true) (p : Price) :
    total (fun a => a.diff p) as xs = dot s p := by
  have e := balance as s xs p
  rw [dot_zero _ (Bool.and_eq_true_iff.mp h).2, Int.zero_add] at e
  exact e

theorem add_prices (as : List Arc) (xs : Vec) (p : Price) :
    total (reduced p) as xs =
      total Arc.cost as xs + total (fun a => a.diff p) as xs := by
  induction as generalizing xs with
  | nil => rfl
  | cons a rest ih =>
    cases xs <;> simp only [total, ih, reduced, Int.mul_add] <;> omega

def residual (p : Price) : List Arc → Vec → Bool
  | [], [] => true
  | a :: rest, x :: xs =>
    decide ((x < a.hi → 0 ≤ reduced p a) ∧ (a.lo < x → reduced p a ≤ 0)) &&
    residual p rest xs
  | _, _ => false

theorem arc_min (l u x y r : Int) (hy : l ≤ y ∧ y ≤ u)
    (ok : (x < u → 0 ≤ r) ∧ (l < x → r ≤ 0)) : x * r ≤ y * r := by
  by_cases h : x = y
  · exact h ▸ Int.le_refl _
  by_cases le : x ≤ y
  · exact Int.mul_le_mul_of_nonneg_right le (ok.1 (by omega))
  · exact Int.mul_le_mul_of_nonpos_right (by omega) (ok.2 (by omega))

theorem reduced_min (as : List Arc) (xs ys : Vec) (p : Price)
    (r : residual p as xs = true) (b : boxed as ys = true) :
    total (reduced p) as xs ≤ total (reduced p) as ys := by
  induction as generalizing xs ys with
  | nil => simp [total]
  | cons a rest ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [residual, boxed, Bool.and_eq_true, decide_eq_true_eq] at r b
        exact Int.add_le_add (arc_min _ _ _ _ _ b.1 r.1) (ih _ _ r.2 b.2)

def Optimal (as : List Arc) (s xs : Vec) (v : Int) : Prop :=
  feasible as s xs = true ∧ total Arc.cost as xs = v ∧
  ∀ ys, feasible as s ys = true → v ≤ total Arc.cost as ys

theorem optimal (as : List Arc) (s xs : Vec) (p : Price) (v : Int)
    (h : feasible as s xs = true) (r : residual p as xs = true)
    (cost : total Arc.cost as xs = v) : Optimal as s xs v := by
  refine ⟨h, cost, ?_⟩
  intro ys hy
  have e := reduced_min as xs ys p r (Bool.and_eq_true_iff.mp hy).1
  rw [add_prices, add_prices, conservation _ _ _ h, conservation _ _ _ hy] at e
  omega

def capacity (p : Price) : List Arc → Int
  | [] => 0
  | a :: rest => max (a.lo * a.diff p) (a.hi * a.diff p) + capacity p rest

theorem cap_bound (as : List Arc) (xs : Vec) (p : Price) (b : boxed as xs = true) :
    total (fun a => a.diff p) as xs ≤ capacity p as := by
  induction as generalizing xs with
  | nil => exact Int.le_refl _
  | cons a rest ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [boxed, Bool.and_eq_true, decide_eq_true_eq] at b
      simp only [total, capacity]
      apply Int.add_le_add _ (ih _ b.2)
      by_cases h : 0 ≤ a.diff p
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right b.1.2 h) (Int.le_max_right _ _)
      · exact Int.le_trans (Int.mul_le_mul_of_nonpos_right b.1.1 (by omega)) (Int.le_max_left _ _)

theorem cut (as : List Arc) (s : Vec) (p : Price) (h : capacity p as < dot s p) :
    ∀ xs, feasible as s xs ≠ true := by
  intro xs hx
  have le := cap_bound as xs p (Bool.and_eq_true_iff.mp hx).1
  rw [conservation _ _ _ hx] at le
  exact Int.not_lt.mpr le h

/-- Convert a network value to common original-model units. The caller must
    still justify the construction of the network, scale and fixed offset. -/
def RegionLower (as : List Arc) (s : Vec) (factor offset bound : Int) : Prop :=
  0 < factor ∧ ∀ ys, feasible as s ys = true →
    bound ≤ offset + factor * total Arc.cost as ys

theorem lift (as : List Arc) (s xs : Vec) (v factor offset bound : Int)
    (best : Optimal as s xs v) (pos : 0 < factor)
    (eq : bound = offset + factor * v) : RegionLower as s factor offset bound := by
  refine ⟨pos, ?_⟩
  intro ys h
  rw [eq]
  exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left (best.2.2 _ h) (by omega)) _

end Flow
