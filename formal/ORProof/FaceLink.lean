import ORProof.Face
import ORProof.BranchBound

/- Interpret equality certificates directly on rational points of a branch task.
   d :: x denotes the point x/d. K clears the prices, not the point. -/
namespace ORProof.FaceLink
open Semantics SymbolicMap BranchBound

structure Price where
  scale : Int
  weights : Point
  deriving DecidableEq

structure Cut where
  path : List Bool
  axis : Nat
  value : Int
  left : Price
  right : Price

/-- A branch log is traversed in chronological order. Only entries on the
    requested path are followed. A split node cannot serve as a leaf. -/
def walk (t : Task) (p : Price) (seen : List Bool) (todo : List Bool) :
    List Cut → Option (Task × Price)
  | [] => if todo.isEmpty then some (t, p) else none
  | c :: cs =>
    if c.path != seen then walk t p seen todo cs
    else match todo with
      | [] => none
      | left :: rest =>
        if legal t c.axis c.value then
          walk (child t c.axis c.value left) (if left then c.left else c.right)
            (seen ++ [left]) rest cs
        else none

def leafAt (t : Task) (p : Price) (log : List Cut) (path : List Bool) :=
  walk t p [] path log

structure Relaxed (t : Task) (d : Int) (x : Point) : Prop where
  positive : 0 < d
  dimension : x.length = t.variables.length
  box : ∀ (i : Nat) (v : Variable), t.variables[i]? = some v →
    v.lo*d ≤ x[i]?.getD 0 ∧ x[i]?.getD 0 ≤ v.hi*d
  rules : ∀ r ∈ rows t, if r.sense == "ge" then r.rhs*d ≤ dot r.coefficients x
    else dot r.coefficients x ≤ r.rhs*d

theorem box_at (vs : List Variable) (x : Point) (h : inside vs x) (i : Nat) (v : Variable)
    (hv : vs[i]? = some v) : v.lo ≤ x[i]?.getD 0 ∧ x[i]?.getD 0 ≤ v.hi := by
  induction vs generalizing x i with
  | nil => simp at hv
  | cons w ws ih =>
    cases x with
    | nil => simp [inside] at h
    | cons a xs =>
      cases i with
      | zero =>
        simp at hv
        subst w
        exact ⟨h.1, h.2.1⟩
      | succ j => exact ih xs h.2.2 j hv

theorem integral (t : Task) (x : Point) (h : (problem t).feasible () x) :
    Relaxed t 1 x := by
  rcases h with ⟨hx, hs⟩
  refine ⟨by decide, dimension _ _ hx, ?_, ?_⟩
  · intro i v hv
    simpa using box_at _ _ hx i v hv
  · intro r hr
    obtain ⟨s, hmem, he⟩ := List.mem_flatMap.mp hr
    have hrow : holds r x = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hs s hmem) r he
    unfold holds at hrow
    split at hrow <;> simp_all

def atBound (t : Task) (p : Price) (d : Int) (x : Point) : Prop :=
  (p.scale * sign t.direction) * (dot t.objective x + t.constant*d) =
    residual t p.scale p.weights * d

def gapForm (t : Task) (p : Price) : Point :=
  (p.scale * sign t.direction * t.constant - residual t p.scale p.weights) ::
    t.objective.map ((p.scale * sign t.direction) * ·)

theorem gap_iff (t : Task) (p : Price) (d : Int) (x : Point) :
    dot (gapForm t p) (d :: x) = 0 ↔ atBound t p d x := by
  rw [gapForm, dot, scale_dot]
  simp only [atBound, Int.mul_add, Int.sub_mul, Int.mul_assoc]
  omega

theorem integer_exclusion (t : Task) (p : Price) (j : Nat) (a b k : Int)
    (pos : 0 < b) (lo : b*k < a) (hi : a < b*(k+1))
    (forced : ∀ d x, Relaxed t d x → atBound t p d x → b * x[j]?.getD 0 = a*d)
    (x : Point) (hx : (problem t).feasible () x) :
    p.scale * (FixedMap.norm t).cost x ≠ residual t p.scale p.weights := by
  intro he
  have h : atBound t p 1 x := by
    simpa [atBound, FixedMap.norm, cost, orient, Int.mul_assoc] using he
  have eq := forced 1 x (integral t x hx) h
  rw [Int.mul_one] at eq
  by_cases le : x[j]?.getD 0 ≤ k
  · have := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt pos)
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show k+1 ≤ x[j]?.getD 0 by omega) (Int.le_of_lt pos)
    omega

inductive Source where
  | row (index : Nat)
  | lo (index : Nat)
  | hi (index : Nat)
  deriving DecidableEq

def label (t : Task) : Source → Option String
  | .row i => ((rows t)[i]?).map Row.rule
  | .lo j | .hi j => (t.variables[j]?).map Variable.name

def form (t : Task) : Source → Point
  | .row i =>
    match (rows t)[i]? with
    | none => []
    | some r => (slack r).offset :: (slack r).coefficients
  | .lo j =>
    match t.variables[j]? with
    | none => []
    | some v => (-v.lo) :: e t.variables.length j
  | .hi j =>
    match t.variables[j]? with
    | none => []
    | some v => v.hi :: neg (e t.variables.length j)

theorem slack_nonneg (t : Task) (d : Int) (x : Point) (h : Relaxed t d x) (s : Source) :
    0 ≤ dot (form t s) (d :: x) := by
  cases s with
  | row i =>
    simp only [form]
    split
    · simp [dot]
    next r hr =>
      have hold := h.rules r (List.mem_of_getElem? hr)
      cases hs : r.sense == "ge" <;>
        simp only [slack, hs, Bool.false_eq_true, ↓reduceIte, dot, negative, Int.neg_mul] at hold ⊢ <;>
        omega
  | lo j =>
    simp only [form]
    split
    · simp [dot]
    next v hv =>
      have ok := (h.box j v hv).1
      rw [dot, Int.neg_mul, unit_dot]
      omega
  | hi j =>
    simp only [form]
    split
    · simp [dot]
    next v hv =>
      have ok := (h.box j v hv).2
      rw [dot, negative, unit_dot]
      omega

def reduced (t : Task) (p : Price) : Point :=
  axpy (-1) (lin t.variables.length p.weights ((rows t).map slack))
    (t.objective.map ((p.scale * sign t.direction) * ·))

def edges (t : Task) (c : Point) (j : Nat) : List (Source × Int) :=
  match t.variables[j]? with
  | none => []
  | some v =>
    let k := c[j]?.getD 0
    let extra : Int := if v.lo = v.hi then 1 else 0
    [(.lo j, max 0 k + extra), (.hi j, max 0 (-k) + extra)]

def support (t : Task) (p : Price) : List (Source × Int) :=
  let rs := (List.range (rows t).length).map fun i => (Source.row i, p.weights[i]?.getD 0)
  let ends := (List.range t.variables.length).flatMap (edges t (reduced t p))
  (rs ++ ends).filter fun item => decide (0 < item.2)

theorem from_task (t : Task) (p : Price) (rs : List Point) (g : Point)
    (hr : (support t p).map (fun a => form t a.1) = rs)
    (hg : gapForm t p = g)
    (d : Int) (x : Point) (hx : Relaxed t d x) (hz : atBound t p d x) :
    Face.nonnegative rs (d :: x) ∧ dot g (d :: x) = 0 := by
  rw [← hr, ← hg]
  refine ⟨?_, (gap_iff t p d x).mpr hz⟩
  intro r h
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  exact slack_nonneg t d x hx a.1

/-- Match the rational number reported to the client, even if the linear
    combination was recorded with a common, unreduced denominator. -/
theorem reduce_ratio (a b u v d y : Int) (hb : 0 < b) (cross : a*v = u*b)
    (raw : b*y = a*d) : v*y = u*d := by
  apply Int.eq_of_mul_eq_mul_left (show b ≠ 0 by omega)
  calc
    b*(v*y) = v*(b*y) := by rw [Int.mul_left_comm]
    _ = v*(a*d) := by rw [raw]
    _ = (a*v)*d := by rw [← Int.mul_assoc, Int.mul_comm v a]
    _ = b*(u*d) := by rw [cross, Int.mul_comm u b, Int.mul_assoc]

end ORProof.FaceLink
