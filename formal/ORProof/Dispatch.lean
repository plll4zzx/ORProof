import ORProof.Optimization

namespace ORProof.Dispatch
open Lean

/-- Optimization, source identity and wall-clock observations are host inputs.
    Neither a positive solver status nor an approval alone authorizes a step. -/
structure Gate where
  now : Nat
  validTo : Nat
  deadline : Nat
  current : String
  planned : String
  requested : String
  proposal : String
  fallback : Bool
  dispatchFor : String
  dispatchUntil : Nat
  needsPurchase : Bool
  purchaseFor : String
  purchaseUntil : Nat
  full : Bool
  feasible : Bool
  score : List Nat
  checked : List Nat
  deriving FromJson, ToExpr

structure Step where
  gate : Option Gate
  adopted : Bool
  continued : Bool
  deriving FromJson, ToExpr

elab "readSteps " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Step)) with
  | .ok steps => return toExpr steps
  | .error e => throwError "invalid decision trace: {e}"

def Eligible (g : Gate) (history : List String) : Prop :=
  g.now < g.validTo ∧ g.planned = g.current ∧ g.requested = g.current ∧
  g.full = true ∧ g.feasible = true ∧ g.score.length = 2 ∧ g.score = g.checked ∧
  g.dispatchFor = g.proposal ∧ g.now < g.dispatchUntil ∧
  (g.needsPurchase = true → g.purchaseFor = g.proposal ∧ g.now < g.purchaseUntil) ∧
  (if g.fallback then g.deadline ≤ g.now ∧ history.head? = some g.proposal
   else g.now < g.deadline ∧ g.proposal ∉ history)

instance (g : Gate) (h : List String) : Decidable (Eligible g h) := by
  unfold Eligible
  split <;> infer_instance

def accepted (h : List String) (s : Step) : Bool :=
  match s.gate with
  | none => !s.adopted && !s.continued
  | some g =>
    let ok := decide (Eligible g h)
    (s.adopted == (ok && !g.fallback)) && (s.continued == (ok && g.fallback))

def nextHistory (h : List String) (s : Step) :=
  match s.gate with
  | some g => if s.adopted then g.proposal :: h else h
  | none => h

def audit : List String → List Step → Bool
  | _, [] => true
  | h, s :: ss => accepted h s && audit (nextHistory h s) ss

def Safe (h : List String) (s : Step) : Prop :=
  (s.adopted = true ∨ s.continued = true) →
  ∃ g, s.gate = some g ∧ Eligible g h ∧ s.continued = g.fallback ∧ s.adopted = !g.fallback

theorem admitted (h : List String) (s : Step) (ok : accepted h s = true) : Safe h s := by
  rcases s with ⟨_ | g, a, c⟩
  · cases a <;> cases c <;> simp_all [Safe, accepted]
  · by_cases p : Eligible g h
    · simp [accepted, p] at ok
      intro _
      exact ⟨g, rfl, p, ok.2, ok.1⟩
    · simp [accepted, p] at ok
      simp [Safe, ok.1, ok.2]

def AllSafe : List String → List Step → Prop
  | _, [] => True
  | h, s :: ss => Safe h s ∧ AllSafe (nextHistory h s) ss

theorem sound (h : List String) (ss : List Step) (ok : audit h ss = true) : AllSafe h ss := by
  induction ss generalizing h with
  | nil => trivial
  | cons s ss ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    exact ⟨admitted h s pair.1, ih _ pair.2⟩

/-- Same objective and a smaller feasible region allow the old optimum to
    survive precisely when the old witness is still feasible. -/
theorem retain {X C : Type} (cost : X → C) (le : C → C → Prop) (old fresh : X → Prop)
    (x : X) (best : ∀ y, old y → le (cost x) (cost y)) (subset : ∀ y, fresh y → old y)
    (checked : fresh x) : fresh x ∧ ∀ y, fresh y → le (cost x) (cost y) :=
  ⟨checked, fun y hy => best y (subset y hy)⟩

end ORProof.Dispatch
