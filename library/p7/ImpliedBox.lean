/- Requires ORProof.SparseScale. Column zero is the homogeneous offset.
   Interpret every constraint as a residual ≤ 0 and minimize the objective. -/
namespace ORProof.ImpliedBox

open ORProof.SparseScale

abbrev Form := Int × Row

structure Model where
  n : Nat
  cost : Form
  rows : List Form

def feasible (m : Model) (x : Point) : Prop :=
  x 0 = 1 ∧ (∀ j, 0 ≤ x j) ∧ ∀ r ∈ m.rows, numerator x r.2 ≤ 0

def betterEq (m : Model) (x y : Point) := numerator x m.cost.2 ≤ numerator y m.cost.2

def inside (u : List Nat) (x : Point) : Prop :=
  ∀ j (b : Nat), u[j]? = some b → x (j+1) ≤ (b : Int)

def validForm (n : Nat) (f : Form) :=
  checks f.1 f.2 && f.2.all (fun t => decide (t.1 ≤ n))

def valid (m : Model) := validForm m.n m.cost && m.rows.all (validForm m.n)

def vec (c : Nat) (v : List Nat) : Point
  | 0 => c
  | j+1 => v.getD j 0

def passes (m : Model) (x : Point) :=
  m.rows.all (fun r => decide (cleared x r.2 ≤ 0))

theorem onRows {m : Model} (ok : valid m = true) (x : Point) :
    passes m x = true ↔ ∀ r ∈ m.rows, numerator x r.2 ≤ 0 := by
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  simp only [passes, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h r mem
    exact (residual (Bool.and_eq_true_iff.mp (hr r mem)).1 x).1.mpr (h r mem)
  · intro h r mem
    exact (residual (Bool.and_eq_true_iff.mp (hr r mem)).1 x).1.mp (h r mem)

theorem witness {m : Model} {v : List Nat} (ok : valid m = true)
    (h : passes m (vec 1 v) = true) : feasible m (vec 1 v) := by
  refine ⟨rfl, ?_, (onRows ok _).mp h⟩
  intro j
  cases j <;> simp [vec]

/- Scatter sparse coefficients into a single accumulator. No upper bounds
   or objective cutoff are assumed during the linear combination. -/
def dot (x : Point) : List Int → Int
  | [] => 0
  | a :: as => a * x 0 + dot (fun j => x (j+1)) as

def addAt : Nat → Int → List Int → List Int
  | 0, a, [] => [a]
  | 0, a, b :: bs => (a+b) :: bs
  | j+1, a, [] => 0 :: addAt j a []
  | j+1, a, b :: bs => b :: addAt j a bs

theorem scatter (x : Point) (j : Nat) (a : Int) (bs : List Int) :
    dot x (addAt j a bs) = a * x j + dot x bs := by
  induction j generalizing x bs with
  | zero => cases bs <;> simp [addAt, dot, Int.add_mul, Int.add_assoc]
  | succ j ih =>
    cases bs <;> simp only [addAt, dot, ih, Int.zero_mul] <;> omega

def addRow (w : Nat) (bs : List Int) : Row → List Int
  | [] => bs
  | (j, _, _, a) :: t => addAt j (w * a) (addRow w bs t)

theorem dotRow (x : Point) (w : Nat) (bs : List Int) (r : Row) :
    dot x (addRow w bs r) = w * cleared x r + dot x bs := by
  induction r with
  | nil => simp [dot, addRow, cleared]
  | cons head t ih =>
    obtain ⟨j,n,d,a⟩ := head
    simp only [addRow, scatter, ih, cleared, Int.mul_add, Int.mul_assoc, Int.add_assoc]

def combine : List Form → List Nat → List Int
  | f :: fs, w :: ws =>
    if w = 0 then combine fs ws else addRow w (combine fs ws) f.2
  | _, _ => []

theorem weighted (x : Point) (fs : List Form) (ws : List Nat)
    (h : ∀ f ∈ fs, cleared x f.2 ≤ 0) : dot x (combine fs ws) ≤ 0 := by
  induction fs generalizing ws with
  | nil => simp [combine, dot]
  | cons f fs ih =>
    have hf := h f (by simp)
    cases ws with
    | nil => simp [combine, dot]
    | cons w ws =>
      have ht := ih ws (fun r hr => h r (by simp [hr]))
      simp only [combine]
      split
      · exact ht
      · rw [dotRow]
        exact Int.add_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hf) ht

def covers (rhs : Int) : List Int → List Nat → Bool
  | [], [] => true
  | a :: as, u :: us =>
    decide (0 < a ∧ rhs < a * ((u : Int) + 1)) && covers rhs as us
  | _, _ => false

theorem isolate {rhs : Int} {as : List Int} {us : List Nat}
    (h : covers rhs as us = true) (x : Point) (nn : ∀ j, 0 ≤ x j) :
    0 ≤ dot x as ∧ ∀ j (b : Nat), us[j]? = some b → (dot x as ≤ rhs → x j ≤ (b : Int)) := by
  induction as generalizing x us with
  | nil =>
    cases us <;> simp_all [covers, dot]
  | cons a as ih =>
    cases us with
    | nil => simp [covers] at h
    | cons u us =>
      simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨pos, strict⟩, ht⟩ := h
      obtain ⟨tail, bound⟩ := ih ht (fun j => x (j+1)) (fun j => nn (j+1))
      have hd := Int.mul_nonneg (Int.le_of_lt pos) (nn 0)
      refine ⟨Int.add_nonneg hd tail, ?_⟩
      intro j b mem le
      simp only [dot] at le
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at mem
        apply Classical.byContradiction
        intro bad
        have := Int.mul_le_mul_of_nonneg_left (show (u : Int) + 1 ≤ x 0 by omega)
          (Int.le_of_lt pos)
        omega
      | succ j => exact bound j b (by simpa using mem) (by omega)

structure Certificate where
  weights : List Nat
  price : Nat
  upper : List Nat

def accepts (m : Model) (z : Point) (c : Certificate) : Bool :=
  decide (c.weights.length = m.rows.length ∧ c.upper.length = m.n) &&
    match addRow c.price (combine m.rows c.weights) m.cost.2 with
    | [] => false
    | constant :: as => covers (c.price * cleared z m.cost.2 - constant) as c.upper

theorem bounded {m : Model} {z : Point} {c : Certificate} (ok : valid m = true)
    (h : accepts m z c = true) {x : Point} (feas : feasible m x)
    (scope : c.price = 0 ∨ betterEq m x z) : inside c.upper x := by
  have wc := weighted x m.rows c.weights
    (fun r mem => of_decide_eq_true (List.all_eq_true.mp ((onRows ok _).mpr feas.2.2) r mem))
  have le : (c.price : Int) * cleared x m.cost.2 ≤ c.price * cleared z m.cost.2 := by
    rcases scope with hp | hc
    · simp [hp]
    · have eq := (order (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 x z).mp hc
      exact Int.mul_le_mul_of_nonneg_left eq (by omega)
  have total := dotRow x c.price (combine m.rows c.weights) m.cost.2
  have hc := (Bool.and_eq_true_iff.mp h).2
  split at hc
  · contradiction
  · rename_i a as e
    rw [e, dot, feas.1, Int.mul_one] at total
    have result := (isolate hc (fun j => x (j+1)) (fun j => feas.2.1 (j+1))).2
    exact fun j b hb => result j b hb (by omega)

def optimal (m : Model) (region : Point → Prop) (x : Point) :=
  feasible m x ∧ region x ∧ ∀ y, feasible m y → region y → betterEq m x y

theorem preserve {m : Model} {z : Point} {c : Certificate} (ok : valid m = true)
    (h : accepts m z c = true) (hz : feasible m z) (x : Point) :
    optimal m (fun _ => True) x ↔ optimal m (inside c.upper) x := by
  constructor
  · rintro ⟨hx, _, best⟩
    exact ⟨hx, bounded ok h hx (.inr (best z hz trivial)), fun y hy _ => best y hy trivial⟩
  · rintro ⟨hx, _, best⟩
    refine ⟨hx, trivial, ?_⟩
    intro y hy _
    by_cases ys : betterEq m y z
    · exact best y hy (bounded ok h hy (.inr ys))
    · have xz := best z hz (bounded ok h hz (.inr (Int.le_refl _)))
      unfold betterEq at *
      omega

theorem line (x d : Point) (t : Int) (r : Row) :
    cleared (fun j => x j + t * d j) r = cleared x r + t * cleared d r := by
  induction r with
  | nil => simp [cleared]
  | cons head tail ih =>
    obtain ⟨j,n,den,a⟩ := head
    simp only [cleared, ih, Int.mul_add, Int.mul_left_comm a t]
    omega

/-- A feasible recession direction witnesses that the indicated coordinate
    has no finite global upper bound. This says nothing about cost descent. -/
theorem escapes {m : Model} {z : Point} {v : List Nat} {j : Nat}
    (ok : valid m = true) (hz : feasible m z) (dir : passes m (vec 0 v) = true)
    (hj : j < m.n ∧ 0 < vec 0 v (j+1)) (k : Nat) :
    ∃ y, feasible m y ∧ (k : Int) < y (j+1) := by
  let d := vec 0 v
  let t : Int := k + 1
  have hp : (0 : Int) ≤ t := by unfold t; omega
  have nn : ∀ i, 0 ≤ d i := by intro i; cases i <;> simp [d, vec]
  refine ⟨fun i => z i + t * d i, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [hz.1, d, vec]
  · exact fun i => Int.add_nonneg (hz.2.1 i) (Int.mul_nonneg hp (nn i))
  · apply (onRows ok _).mp
    apply List.all_eq_true.mpr
    intro r mem
    have a : cleared z r.2 ≤ 0 :=
      of_decide_eq_true (List.all_eq_true.mp ((onRows ok z).mpr hz.2.2) r mem)
    have b : cleared d r.2 ≤ 0 := of_decide_eq_true (List.all_eq_true.mp dir r mem)
    apply decide_eq_true
    rw [line]
    exact Int.add_nonpos a (Int.mul_nonpos_of_nonneg_of_nonpos hp b)
  · have ht := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d (j+1) from hj.2) hp
    have ha := hz.2.1 (j+1)
    rw [Int.mul_one] at ht
    change (k : Int) < z (j+1) + t * d (j+1)
    unfold t at *
    omega


private theorem sameForm {n : Nat} {x y : Point} (eq : ∀ j, j ≤ n → x j = y j)
    (r : Row) (h : ∀ t ∈ r, t.1 ≤ n) : numerator x r = numerator y r := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j, a, d, b⟩ := t
    have hj : j ≤ n := h (j, a, d, b) (by simp)
    simp only [numerator, eq j hj, ih (fun t mem => h t (by simp [mem]))]

/-- Every candidate that matters has an n-entry representative in the box.
    Extra values of the total function beyond column n cannot affect cost. -/
theorem represent {m : Model} {z : Point} {c : Certificate} (ok : valid m = true)
    (h : accepts m z c = true) {x : Point} (hx : feasible m x)
    (scope : c.price = 0 ∨ betterEq m x z) :
    ∃ v : List Nat, v.length = m.n ∧ inside c.upper (vec 1 v) ∧ feasible m (vec 1 v) ∧
      (∀ j, j ≤ m.n → vec 1 v j = x j) ∧ numerator (vec 1 v) m.cost.2 = numerator x m.cost.2 := by
  let v := (List.range m.n).map (fun i => (x (i+1)).toNat)
  have eq : ∀ j, j ≤ m.n → vec 1 v j = x j := by
    intro j hj
    cases j with
    | zero => exact hx.1.symm
    | succ i =>
      have hi : i < m.n := hj
      simp only [vec, v, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map, Option.getD]
      exact Int.toNat_of_nonneg (hx.2.1 _)
  have same (f : Form) (good : validForm m.n f = true) :
      numerator (vec 1 v) f.2 = numerator x f.2 :=
    sameForm eq f.2 (fun t mem => of_decide_eq_true
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 t mem))
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨v, by simp [v], ?_, ⟨rfl, ?_, ?_⟩, eq, same _ hc⟩
  · intro j b mem
    have len : c.upper.length = m.n := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp mem
    rw [eq _ (by omega)]
    exact bounded ok h hx scope _ _ mem
  · intro j
    cases j <;> simp [vec]
  · intro r mem
    rw [same r (List.all_eq_true.mp hr r mem)]
    exact hx.2.2 r mem

theorem originalCost {m : Model} {x : Point} {a b : Int} (ok : valid m = true)
    (value : cleared x m.cost.2 * b = m.cost.1 * a) :
    numerator x m.cost.2 * b = denom m.cost.2 * a := by
  have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hs : 0 < m.cost.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hs)
  rw [← Int.mul_assoc, (exactValue hc x).2, Int.mul_assoc, value, Int.mul_left_comm]

def finiteBest (m : Model) (us : List Nat) (x : Point) :=
  feasible m x ∧ inside us x ∧
    ∀ v : List Nat, v.length = m.n → inside us (vec 1 v) → feasible m (vec 1 v) →
      betterEq m x (vec 1 v)

/-- Finite search can discharge the original optimality contract. This
    equivalence does not itself assert that an algorithm scanned the box. -/
theorem transfer {m : Model} {z : Point} {c : Certificate} (ok : valid m = true)
    (h : accepts m z c = true) (hz : feasible m z) (x : Point) :
    optimal m (fun _ => True) x ↔ finiteBest m c.upper x := by
  constructor
  · intro best
    obtain ⟨hx, box, hs⟩ := (preserve ok h hz x).mp best
    exact ⟨hx, box, fun v _ hv hf => hs _ hf hv⟩
  · rintro ⟨hx, _, hs⟩
    have compare (y : Point) (hy : feasible m y) (le : betterEq m y z) : betterEq m x y := by
      obtain ⟨v, len, box, hf, _, eq⟩ := represent ok h hy (.inr le)
      unfold betterEq
      rw [← eq]
      exact hs v len box hf
    refine ⟨hx, trivial, ?_⟩
    intro y hy _
    by_cases le : betterEq m y z
    · exact compare y hy le
    · have xz := compare z hz (Int.le_refl _)
      unfold betterEq at *
      omega

end ORProof.ImpliedBox
