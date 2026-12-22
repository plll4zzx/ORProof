import ORProof.Neighborhood
import ORProof.Enclosure

namespace ORProof.Descent

/-- Allow partial neighborhoods and signed integer costs. Infeasible proposals
    are charged, but cannot improve. The dual shifts prices only for descent. -/
structure Guarded (X A : Type) where
  valid : X → Bool
  value : X → Int
  lower : Int
  bound : ∀ x, valid x = true → lower ≤ value x
  propose : X → A → X
  actions : List A

namespace Guarded
variable {X A : Type} (g : Guarded X A)

def accept (x : X) (a : A) : X :=
  let y := g.propose x a
  if g.valid y then y else x

def plan : Plan X A where
  feasible := fun x => g.valid x = true
  cost := fun x => g.value x - g.lower
  move := g.accept
  actions := g.actions
  preserves := by
    intro x hx a _
    simp only [accept]
    split <;> assumption
  floor := by intro x h; have := g.bound x h; omega

theorem minimum_iff (x : X) :
    g.plan.minimum x ↔
      ∀ a ∈ g.actions, g.valid (g.propose x a) = true → g.value x ≤ g.value (g.propose x a) := by
  simp only [Plan.minimum,plan,accept]
  constructor
  · intro h a ha ok
    specialize h a ha
    rw [if_pos ok] at h
    omega
  · intro h a ha
    split
    · next ok => have := h a ha ok; omega
    · exact Int.le_refl _

theorem strict {x : X} {a : A} (better : g.plan.cost (g.plan.move x a) < g.plan.cost x) :
    g.valid (g.propose x a) = true ∧ g.plan.move x a = g.propose x a ∧
    g.value (g.propose x a) < g.value x := by
  simp only [plan,accept] at *
  split at better
  · next ok => exact ⟨ok,if_pos ok,by omega⟩
  · omega

end Guarded
end ORProof.Descent

namespace ORProof.Hamming
open Enclosure Descent

abbrev Action := Nat × Int
abbrev Point := List Int

/-- Each axis is paired with every absolute value in its signed interval.
    Restoring the current value is an inspected but neutral action. -/
def actions : Queue.Box → List Action
  | [] => []
  | (l,h)::b => (Frontier.valuesIn l h).map (fun v => (0,v)) ++
    (actions b).map (fun a => (a.1+1,a.2))

def change (x : Point) (a : Action) := x.set a.1 a.2

def distance : Point → Point → Nat
  | i::x, j::y => (if i = j then 0 else 1) + distance x y
  | [], y => y.length
  | x, [] => x.length

theorem zero {x y : Point} : distance x y = 0 ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [distance]
  | cons i x ih =>
    cases y with
    | nil => simp [distance]
    | cons j y => by_cases h : i = j <;> simp [distance,ih,h]

theorem near (x : Point) (a : Action) : distance x (change x a) ≤ 1 := by
  induction x generalizing a with
  | nil => simp [distance,change]
  | cons i x ih =>
    obtain ⟨j,v⟩ := a
    cases j with
    | zero =>
      have eq : distance x x = 0 := zero.mpr rfl
      simp [distance,change,eq]
      split <;> decide
    | succ j => simpa [change,distance] using ih (j,v)

private theorem inside {p : Int × Int} {b : Queue.Box} {i : Int} {x : Point} :
    Queue.contains (p::b) (i::x) = true ↔ (p.1 ≤ i ∧ i ≤ p.2) ∧ Queue.contains b x = true := by
  simp [Queue.contains]
  exact and_left_comm

/-- Exhaust the Hamming ball without enumerating the Cartesian product. -/
theorem cover {b : Queue.Box} {x y : Point}
    (hx : Queue.contains b x = true) (hy : Queue.contains b y = true) (d : distance x y ≤ 1) :
    y = x ∨ ∃ a ∈ actions b, change x a = y := by
  induction b generalizing x y with
  | nil =>
    cases x <;> cases y <;> simp_all [Queue.contains]
  | cons p b ih =>
    cases x with
    | nil => simp [Queue.contains] at hx
    | cons i x =>
      cases y with
      | nil => simp [Queue.contains] at hy
      | cons j y =>
        obtain ⟨l,h⟩ := p
        obtain ⟨rangeY,by'⟩ := inside.mp hy
        by_cases e : i = j
        · subst j
          simp [distance] at d
          rcases ih (inside.mp hx).2 by' d with rfl | ⟨⟨k,v⟩,mem,eq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨(k+1,v),List.mem_append_right _
              (List.mem_map.mpr ⟨(k,v),mem,rfl⟩),congrArg (List.cons i) eq⟩
        · simp [distance,e] at d
          have equal : x = y := zero.mp (by omega)
          subst y
          exact Or.inr ⟨(0,j),List.mem_append_left _
            (List.mem_map.mpr ⟨j,(Frontier.exactRange l h j).mpr rangeY,rfl⟩),rfl⟩

def valid (m : Model) (b : Queue.Box) (x : Point) :=
  Queue.contains b x && accepts x m.constraints

def space (m : Model) (b : Queue.Box) : Guarded Point Action where
  valid := valid m b
  value := m.value
  lower := (m.annotate b).dual
  bound := by
    intro x hx
    obtain ⟨inside,ok⟩ := Bool.and_eq_true_iff.mp hx
    exact (Model.sound ok inside).2
  propose := change
  actions := actions b

def localOne (m : Model) (b : Queue.Box) (x : Point) : Prop :=
  ∀ y, valid m b y = true → distance x y ≤ 1 →
    if m.maximize then eval y m.cost ≤ eval x m.cost else eval x m.cost ≤ eval y m.cost

theorem optimal_iff {m : Model} {b : Queue.Box} {x : Point} (hx : valid m b x = true) :
    (space m b).plan.minimum x ↔ localOne m b x := by
  rw [Guarded.minimum_iff]
  have dir (y : Point) : m.value x ≤ m.value y ↔
      if m.maximize then eval y m.cost ≤ eval x m.cost else eval x m.cost ≤ eval y m.cost := by
    cases e : m.maximize <;> simp [Model.value,e]
  constructor
  · intro h y hy d
    apply (dir y).mp
    rcases cover (Bool.and_eq_true_iff.mp hx).1 (Bool.and_eq_true_iff.mp hy).1 d with rfl | ⟨a,ha,rfl⟩
    · exact Int.le_refl _
    · exact h a ha hy
  · intro h a _ ok
    exact (dir _).mpr (h _ ok (near x a))

/-- Retain both the feasibility test and the unshifted objective, even for
    a discarded proposal. These readings distinguish rejection from a tie. -/
def readings (m : Model) (b : Queue.Box) (x : Point) (as : List Action) :=
  as.map fun a => (a, valid m b (change x a), eval (change x a) m.cost)

end ORProof.Hamming
