/- Substitution of fixed columns in a signed integer model.
   Both column maps use zero-based indices. Sparse rows reserve index zero
   for the constant. No local infeasibility result is exported globally. -/
namespace ORProof.Neighborhood
open ORProof.SparseDual ORProof.SparseBytes

abbrev Route := Nat → Option Nat

def lift (route : Route) (old y : ORProof.SparseDual.Point) : ORProof.SparseDual.Point
  | 0 => 1
  | j+1 => match route j with
    | none => old (j+1)
    | some k => y (k+1)

def substitute (route : Route) (old : ORProof.SparseDual.Point) (r : Row) : Row :=
  r.map fun
    | (0,a) => (0,a)
    | (j+1,a) => match route j with
      | none => (0,a * old (j+1))
      | some k => (k+1,a)

def project (m : Model) (route : Route) (old : ORProof.SparseDual.Point) (names : List String) : Model :=
  ⟨names, m.rows.map (substitute route old), substitute route old m.objective⟩

def fixed (route : Route) (old x : ORProof.SparseDual.Point) :=
  ∀ j, route j = none → x (j+1) = old (j+1)

theorem score (route : Route) (old y : ORProof.SparseDual.Point) (r : Row) (one : y 0 = 1) :
    dot y (substitute route old r) = dot (lift route old y) r := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    rcases e with ⟨_ | j,a⟩
    · simp [substitute, dot, lift, one] at ih ⊢
      exact ih
    · cases h : route j <;> simp [substitute, dot, lift, one, h] at ih ⊢ <;> exact ih

theorem feasible (m : Model) (route : Route) (old y : ORProof.SparseDual.Point) (names : List String)
    (one : y 0 = 1) :
    Feasible (project m route old names) y ↔ Feasible m (lift route old y) := by
  constructor
  · intro h
    refine ⟨rfl, ?_⟩
    intro r hr
    rw [← score _ _ _ _ one]
    exact h.2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  · intro h
    refine ⟨one, ?_⟩
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    rw [score _ _ _ _ one]
    exact h.2 r hr

theorem attainable (m : Model) (route : Route) (back : Nat → Nat) (old : ORProof.SparseDual.Point)
    (names : List String) (cost : Int)
    (inverse : ∀ j k, route j = some k → back k = j) :
    (∃ y, Feasible (project m route old names) y ∧
      dot y (project m route old names).objective = cost) ↔
    (∃ x, Feasible m x ∧ fixed route old x ∧ dot x m.objective = cost) := by
  constructor
  · rintro ⟨y,hy,price⟩
    refine ⟨lift route old y, (feasible _ _ _ _ _ hy.1).mp hy, ?_, ?_⟩
    · intro j hj
      simp [lift,hj]
    · rw [← score _ _ _ _ hy.1]
      exact price
  · rintro ⟨x,hx,agree,price⟩
    let y : ORProof.SparseDual.Point := fun i => match i with
      | 0 => 1
      | k+1 => x (back k+1)
    have one : y 0 = 1 := rfl
    have eq : lift route old y = x := by
      funext i
      cases i with
      | zero => exact hx.1.symm
      | succ j =>
        cases h : route j with
        | none => simp [lift,h,agree j h]
        | some k => simp [lift,h,y,inverse j k h]
    refine ⟨y, (feasible _ _ _ _ _ one).mpr ?_, ?_⟩
    · rwa [eq]
    · change dot y (substitute route old m.objective) = cost
      rwa [score _ _ _ _ one,eq]

def routeOf : List Nat → Route
  | [] => fun _ => none
  | a :: rest => fun j => if j = a then some 0 else (routeOf rest j).map Nat.succ

def backOf : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, k+1 => backOf rest k

theorem inverse (free : List Nat) (j k : Nat) (h : routeOf free j = some k) :
    backOf free k = j := by
  induction free generalizing k with
  | nil => simp [routeOf] at h
  | cons a rest ih =>
    by_cases ha : j = a
    · simp [routeOf,ha] at h
      subst k
      exact ha.symm
    · simp only [routeOf, if_neg ha] at h
      cases he : routeOf rest j with
      | none => simp [he] at h
      | some p =>
        simp [he] at h
        subst k
        exact ih p he

def vec (xs : List Int) : ORProof.SparseDual.Point
  | 0 => 1
  | j+1 => xs[j]?.getD 0

def slice (m : Model) (free : List Nat) (old : ORProof.SparseDual.Point) : Model :=
  project m (routeOf free) old (free.map fun j => m.names[j]?.getD "")

def atCost (m : Model) (price : Int) := ∃ y, Feasible m y ∧ dot y m.objective = price

def Exchange (m : Model) (free : List Nat) (old y : ORProof.SparseDual.Point) (before after : Int) :=
  Feasible m old ∧ dot old m.objective = before ∧ after < before ∧
  Feasible (slice m free old) y ∧
  Feasible m (lift (routeOf free) old y) ∧
  dot (lift (routeOf free) old y) m.objective = after ∧
  (∀ z, atCost (slice m free old) z ↔
    ∃ x, Feasible m x ∧ fixed (routeOf free) old x ∧ dot x m.objective = z)

def checks (m : Model) (x : ORProof.SparseDual.Point) :=
  m.rows.all fun r => decide (dot x r ≤ 0)

def values (n : Nat) (x : ORProof.SparseDual.Point) := (List.range n).map fun j => x (j+1)

def correctMap (n : Nat) (free : List Nat) (old ys : List Int) : Prop :=
  free.Nodup ∧ (free.all fun j => decide (j < n)) = true ∧
  old.length = n ∧ ys.length = free.length

instance (n : Nat) (free : List Nat) (old ys : List Int) :
    Decidable (correctMap n free old ys) := by unfold correctMap; infer_instance

theorem exchange (m : Model) (free : List Nat) (old ys : List Int) (before after : Int)
    (ok : checks m (vec old) = true)
    (price : dot (vec old) m.objective = before)
    (validStep : checks (slice m free (vec old)) (vec ys) = true)
    (cost : dot (vec ys) (slice m free (vec old)).objective = after)
    (better : after < before) : Exchange m free (vec old) (vec ys) before after := by
  have a : Feasible m (vec old) := by
    exact ⟨rfl, by simpa only [checks,List.all_eq_true,decide_eq_true_eq] using ok⟩
  have b : Feasible (slice m free (vec old)) (vec ys) := by
    exact ⟨rfl, by simpa only [checks,List.all_eq_true,decide_eq_true_eq] using validStep⟩
  refine ⟨a, price, better, b, (feasible _ _ _ _ _ b.1).mp b, ?_, ?_⟩
  · rw [← score _ _ _ _ b.1]
    exact cost
  · intro z
    exact attainable m (routeOf free) (backOf free) (vec old)
      (free.map fun j => m.names[j]?.getD "") z (inverse free)

end ORProof.Neighborhood
