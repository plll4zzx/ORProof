/- Integer currency after clearing the denominators. The shipping cost is
   unchanged by opening recovery. Flow certificates are checked separately. -/
namespace Opening

inductive Mode where
  | forced | closed | free
  deriving DecidableEq

structure Site where
  mode : Mode
  capacity : Nat
  fixed : Nat
  rate : Nat
  used : Nat

namespace Site

def valid (s : Site) : Bool :=
  decide (0 < s.capacity ∧ s.used ≤ s.capacity) &&
  match s.mode with
  | .forced => true
  | .closed => decide (s.used = 0)
  | .free => decide (s.fixed = s.rate * s.capacity)

def allows (s : Site) (y : Bool) : Prop :=
  match y with
  | true => s.mode ≠ .closed
  | false => s.mode ≠ .forced ∧ s.used = 0

def price (s : Site) (y : Bool) := if y then s.fixed else 0

def recover (s : Site) : Bool :=
  match s.mode with
  | .forced => true
  | .closed => false
  | .free => decide (0 < s.used)

def charge (s : Site) : Nat :=
  match s.mode with
  | .forced => s.fixed
  | .closed => 0
  | .free => s.rate * s.used

def loss (s : Site) : Nat :=
  match s.mode with
  | .free => if 0 < s.used then s.rate * (s.capacity - s.used) else 0
  | _ => 0

theorem lower (s : Site) (h : s.valid = true) (y : Bool) (a : s.allows y) :
    s.charge ≤ s.price y := by
  cases s with
  | mk mode cap fee rate used =>
    cases mode <;> cases y <;> simp [valid, allows, charge, price] at h a ⊢
    · rw [a, Nat.mul_zero]
    · rw [h.2]
      exact Nat.mul_le_mul_left _ h.1.2

theorem exact_recovery (s : Site) (h : s.valid = true) :
    s.allows s.recover ∧ s.price s.recover = s.charge + s.loss := by
  cases s with
  | mk mode cap fee rate used =>
    cases mode <;> simp [valid, recover, price, allows, charge, loss] at h ⊢
    · exact h.2
    · by_cases hu : 0 < used
      · simp [hu, allows]
        rw [← Nat.mul_add, Nat.add_sub_of_le h.1.2, h.2]
      · have hz : used = 0 := by omega
        simp [hz, allows]
end Site

def allows : List Site → List Bool → Prop
  | [], [] => True
  | s :: ss, y :: ys => s.allows y ∧ allows ss ys
  | _, _ => False

def price : List Site → List Bool → Nat
  | s :: ss, y :: ys => s.price y + price ss ys
  | _, _ => 0

def charge (ss : List Site) := (ss.map Site.charge).sum
def loss (ss : List Site) := (ss.map Site.loss).sum
def recover (ss : List Site) := ss.map Site.recover

theorem lower (ss : List Site) (h : ss.all Site.valid = true)
    (ys : List Bool) (a : allows ss ys) : charge ss ≤ price ss ys := by
  induction ss generalizing ys with
  | nil => simp [charge]
  | cons s ss ih =>
    cases ys with
    | nil => exact False.elim a
    | cons y ys =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      change s.allows y ∧ allows ss ys at a
      change s.charge + charge ss ≤ s.price y + price ss ys
      exact Nat.add_le_add (s.lower h.1 y a.1) (ih h.2 ys a.2)

theorem exact_recovery (ss : List Site) (h : ss.all Site.valid = true) :
    allows ss (recover ss) ∧ price ss (recover ss) = charge ss + loss ss := by
  induction ss with
  | nil => exact ⟨trivial, rfl⟩
  | cons s ss ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ok, cost⟩ := s.exact_recovery h.1
    obtain ⟨oks, costs⟩ := ih h.2
    refine ⟨⟨ok, oks⟩, ?_⟩
    change s.price s.recover + price ss (recover ss) =
      s.charge + charge ss + (s.loss + loss ss)
    omega

/-- A lower bound for the relaxed flows transfers to every original plan
    for which the load projection, branch and shipping costs agree. -/
theorem transfer (lo shipping : Nat) (ss : List Site) (ys : List Bool)
    (bound : lo ≤ shipping + charge ss) (h : ss.all Site.valid = true)
    (a : allows ss ys) : lo ≤ shipping + price ss ys :=
  Nat.le_trans bound (Nat.add_le_add_left (lower ss h ys a) _)

/-- A concrete flow projection. The lower inequality quantifies over opening
    assignments for this load. The flow optimum across loads is a separate premise. -/
def Claim (ss : List Site) (ys : List Bool) (shipping lo hi : Nat) : Prop :=
  ss.all Site.valid = true ∧
  (∀ zs, allows ss zs → lo ≤ shipping + price ss zs) ∧
  allows ss ys ∧ shipping + price ss ys = hi ∧ hi = lo + loss ss

theorem certify (ss : List Site) (ys : List Bool) (shipping lo hi : Nat)
    (h : ss.all Site.valid = true)
    (hy : recover ss = ys)
    (hl : shipping + charge ss = lo)
    (hu : shipping + price ss ys = hi) : Claim ss ys shipping lo hi := by
  subst ys
  obtain ⟨a, e⟩ := exact_recovery ss h
  refine ⟨h, ?_, a, hu, ?_⟩
  · intro zs az
    exact transfer lo shipping ss zs (Nat.le_of_eq hl.symm) h az
  · omega

end Opening
