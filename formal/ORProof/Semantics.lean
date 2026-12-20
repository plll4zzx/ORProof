import Lean
import ORProof.Optimization
import ORProof.Transform
import ORProof.Loop

/- Finite scenarios, one decision before observation. The input decoder is an
   elaborator, not a proof tactic. Its output is ordinary kernel data. -/
namespace ORProof.Semantics
open Lean

structure Variable where
  name : String
  lo : Int
  hi : Int
  deriving FromJson, ToExpr, DecidableEq

structure Row where
  rule : String
  coefficients : List Int
  sense : String
  rhs : Int
  deriving FromJson, ToExpr, DecidableEq

structure Scenario where
  name : String
  rows : List Row
  deriving FromJson, ToExpr, DecidableEq

structure Task where
  schema : String
  unit : String
  quantifier : String
  coverage : String
  guarantee : String
  variables : List Variable
  scenarios : List Scenario
  direction : String
  objective : List Int
  constant : Int
  deriving FromJson, ToExpr, DecidableEq

elab "readTask " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Task)) with
  | .ok t => return toExpr t
  | .error msg => throwError "invalid task: {msg}"

abbrev Point := List Int

def box : List Variable → List Point
  | [] => [[]]
  | v :: vs => (List.range (v.hi - v.lo + 1).toNat).flatMap fun k =>
      (box vs).map fun tail => (v.lo + (k : Nat)) :: tail

def inside : List Variable → Point → Prop
  | [], [] => True
  | v :: vs, a :: xs => v.lo ≤ a ∧ a ≤ v.hi ∧ inside vs xs
  | _, _ => False

theorem coverage (vs : List Variable) (p : Point) : p ∈ box vs ↔ inside vs p := by
  induction vs generalizing p with
  | nil => cases p <;> simp [box, inside]
  | cons v vs ih =>
    cases p with
    | nil => simp [box, inside]
    | cons a xs =>
      simp only [box, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq, inside]
      constructor
      · rintro ⟨k, hk, tail, ht, e, rfl⟩
        exact ⟨by omega, by omega, (ih tail).mp ht⟩
      · rintro ⟨l,h,t⟩
        exact ⟨(a-v.lo).toNat, by omega, xs, (ih xs).mpr t, by omega, rfl⟩

def dot : List Int → Point → Int
  | a :: as, b :: bs => a*b + dot as bs
  | _, _ => 0

def valid (t : Task) : Bool :=
  t.schema == "orproof.fixed.v1" && t.unit != "" &&
  t.quantifier == "fixed_all" && t.coverage == "complete" && (t.guarantee == "optimal" || t.guarantee == "feasible") &&
  (t.direction == "minimize" || t.direction == "maximize") &&
  !t.variables.isEmpty && !t.scenarios.isEmpty &&
  decide (t.variables.map Variable.name).Nodup &&
  decide (t.scenarios.map Scenario.name).Nodup &&
  t.objective.length == t.variables.length &&
  (t.variables.all fun v => v.name != "" && decide (v.lo ≤ v.hi)) &&
  t.scenarios.all fun s => s.name != "" && !s.rows.isEmpty &&
    decide (s.rows.map Row.rule).Nodup &&
    s.rows.all fun r => r.rule != "" && r.coefficients.length == t.variables.length &&
      (r.sense == "ge" || r.sense == "le")

def accepts (s : Scenario) (p : Point) : Bool :=
  s.rows.all fun r =>
    let a := dot r.coefficients p
    if r.sense == "ge" then decide (r.rhs ≤ a) else decide (a ≤ r.rhs)

def safe (t : Task) (p : Point) : Bool := t.scenarios.all fun s => accepts s p
def cost (t : Task) (p : Point) := dot t.objective p + t.constant
def better (t : Task) (a b : Int) : Bool :=
  if t.direction == "maximize" then decide (b ≤ a) else decide (a ≤ b)

/-- Typed affine syntax after name binding. Each column is one addition of
    coefficient times a named integer. A comparison always has type Bool. -/
structure Affine where
  offset : Int
  columns : List (Int × String)
  deriving FromJson, ToExpr, DecidableEq

structure Typed where
  rows : List (List (Affine × Affine))
  objective : Affine
  deriving FromJson, ToExpr, DecidableEq

elab "readTyped " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Typed)) with
  | .ok t => return toExpr t
  | .error e => throwError e

def linear (vs : List Variable) (cs : List Int) (b : Int) : Affine :=
  ⟨b, cs.zip (vs.map Variable.name)⟩

def inequality (vs : List Variable) (r : Row) : Affine × Affine :=
  let a := linear vs r.coefficients 0
  let b : Affine := ⟨r.rhs, []⟩
  if r.sense == "ge" then (b,a) else (a,b)

def syntaxOf (t : Task) : Typed :=
  ⟨t.scenarios.map (fun s => s.rows.map (inequality t.variables)),
   linear t.variables t.objective t.constant⟩

abbrev Env := String → Int

def Affine.eval (e : Affine) (ρ : Env) : Int :=
  e.columns.foldl (fun z col => z + col.1 * ρ col.2) e.offset

def Typed.accepts (ir : Typed) (ρ : Env) : Bool :=
  ir.rows.all fun rs => rs.all fun r => decide (r.1.eval ρ ≤ r.2.eval ρ)

def assignment (vs : List Variable) (ρ : Env) := vs.map fun v => ρ v.name

theorem linear_eval (vs : List Variable) (cs : List Int) (b : Int) (ρ : Env) :
    (linear vs cs b).eval ρ = dot cs (assignment vs ρ) + b := by
  induction vs generalizing cs b with
  | nil => cases cs <;> simp [linear, Affine.eval, assignment, dot]
  | cons v vs ih =>
    cases cs with
    | nil => simp [linear, Affine.eval, assignment, dot]
    | cons c cs =>
      change (linear vs cs (b + c * ρ v.name)).eval ρ =
        c * ρ v.name + dot cs (assignment vs ρ) + b
      rw [ih]
      omega

theorem correspondence (t : Task) (ir : Typed) (h : ir = syntaxOf t) (ρ : Env) :
    ir.accepts ρ = safe t (assignment t.variables ρ) ∧
    ir.objective.eval ρ = cost t (assignment t.variables ρ) := by
  subst ir
  constructor
  · simp only [Typed.accepts, syntaxOf, safe, accepts, List.all_map, Function.comp_def]
    apply congrArg (List.all t.scenarios)
    funext s
    apply congrArg (List.all s.rows)
    funext r
    unfold inequality
    dsimp
    split <;> simp [linear_eval, show ∀ z : Int, Affine.eval ⟨z, []⟩ ρ = z from fun _ => rfl]
  · exact linear_eval _ _ _ _

def problem (t : Task) : Optimization Unit Point Int where
  domain := fun _ => valid t
  feasible := fun _ p => inside t.variables p ∧ safe t p
  cost := fun _ => cost t
  noWorse := fun a b => better t a b

def boundB (t : Task) (b : Int) :=
  (box t.variables).all fun p => !safe t p || better t b (cost t p)

theorem bound (t : Task) (b : Int) (h : boundB t b = true) :
    ∀ p, (problem t).feasible () p → (problem t).noWorse b ((problem t).cost () p) := by
  rintro p ⟨mem, ok⟩
  have step := List.all_eq_true.mp h p ((coverage _ _).mpr mem)
  simpa [problem,ok] using step

def Possible (t : Task) (p : Point) : Prop :=
  (problem t).domain () ∧ (problem t).feasible () p

theorem witness (t : Task) (p : Point)
    (v : valid t = true) (mem : p ∈ box t.variables) (ok : safe t p = true) :
    Possible t p := ⟨v, (coverage _ _).mp mem, ok⟩

def Impossible (t : Task) : Prop :=
  (problem t).domain () ∧ ∀ p, ¬ (problem t).feasible () p

theorem empty (t : Task) (v : valid t = true)
    (all : (box t.variables).all (fun p => !safe t p) = true) : Impossible t := by
  refine ⟨v, ?_⟩
  rintro p ⟨mem, ok⟩
  have step := List.all_eq_true.mp all p ((coverage _ _).mpr mem)
  simp [ok] at step

def Claim (t : Task) (p : Point) (b : Int) : Prop :=
  (problem t).domain () ∧ cost t p = b ∧ (problem t).Optimal () p

/-- The host chooses the guarantee. An infeasible response must refute
    feasibility on the complete domain, regardless of the requested guarantee. -/
def Requested (t : Task) : Option (Point × Int) → Prop
  | none => Impossible t
  | some (p,b) => if t.guarantee = "optimal" then Claim t p b else Possible t p

theorem certify (t : Task) (p : Point) (b : Int)
    (v : valid t = true) (mem : p ∈ box t.variables)
    (ok : safe t p = true) (eq : cost t p = b) (all : boundB t b = true) :
    Claim t p b :=
  ⟨v, eq, Optimization.close (problem t) (bound t b all)
    ⟨(coverage _ _).mp mem, ok⟩ eq⟩

/-- Adding hard rules shrinks the feasible set. An old minimum bound
    transfers, even when the former optimal witness fails a new rule. -/
def minimum (t : Task) : Transform.Model Point :=
  ⟨(problem t).feasible (), cost t⟩

theorem reuseLower (old new : Task) (b : Int)
    (vars : new.variables = old.variables) (rows : old.scenarios ⊆ new.scenarios)
    (obj : new.objective = old.objective) (offset : new.constant = old.constant)
    (h : Transform.Bound (minimum old) b) : Transform.Bound (minimum new) b := by
  have rel : Transform.Relaxes (minimum new) (minimum old) Eq id := by
    rintro x ⟨hx,hx'⟩
    refine ⟨x, ⟨vars ▸ hx, ?_⟩, rfl, ?_⟩
    · exact List.all_eq_true.mpr fun s hs => List.all_eq_true.mp hx' s (rows hs)
    · simp [minimum, cost, obj, offset]
  exact Transform.liftBound rel (fun _ _ le => le) h

/-- Algorithm-level obligations use the very same optimality postcondition. -/
theorem runOptimal {S A : Type} (t : Task) (m : Loop.Machine S A Point)
    {inv : S → Prop} {rank : S → Nat}
    (h : Loop.Obligations m ((problem t).Optimal ()) inv rank) (s : S) (init : inv s) :
    Loop.Within m ((problem t).Optimal ()) (rank s + 1) s :=
  Loop.sound m _ h s init

/-- One irrevocable decision. At stage k only the first k signals are public. -/
structure Observation where
  name : String
  rules : List String
  history : List String
  deriving FromJson, ToExpr, DecidableEq

structure Information where
  schema : String
  source_sha256 : String
  decision_stage : Nat
  scenarios : List Observation
  deriving FromJson, ToExpr

elab "readInformation " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Information)) with
  | .ok o => return toExpr o
  | .error msg => throwError "invalid information: {msg}"

abbrev Cases := List (Scenario × Observation)

def casesOf (t : Task) (o : Information) : Cases := t.scenarios.zip o.scenarios

def linked (t : Task) (o : Information) (digest : String) (horizon : Nat) : Bool :=
  valid t && o.schema == "orproof.information.v1" && o.source_sha256 == digest &&
  decide (o.decision_stage ≤ horizon) &&
  o.scenarios.length == t.scenarios.length &&
  decide (((casesOf t o).map Prod.fst) = t.scenarios) &&
  (casesOf t o).all fun (s,r) =>
    s.name == r.name && s.rows.map Row.rule == r.rules && r.history.length == horizon

def Admissible (vs : List Variable) (cs : Cases) (k : Nat)
    (π : List String → Point) : Prop :=
  ∀ c ∈ cs, inside vs (π (c.2.history.take k)) ∧ accepts c.1 (π (c.2.history.take k)) = true

def Works (vs : List Variable) (cs : Cases) (k : Nat) : Prop :=
  ∃ π, Admissible vs cs k π

def canDecide (vs : List Variable) (cs : Cases) (k : Nat) : Bool :=
  cs.all fun c => (box vs).any fun p =>
    cs.all fun d => if d.2.history.take k = c.2.history.take k then accepts d.1 p else true

theorem canDecide_iff (vs : List Variable) (cs : Cases) (k : Nat) :
    canDecide vs cs k = true ↔ Works vs cs k := by
  simp only [canDecide, List.all_eq_true, List.any_eq_true, coverage]
  constructor
  · intro h
    have pick : ∀ u : List String, ∃ p, ∀ d ∈ cs, d.2.history.take k = u →
        inside vs p ∧ accepts d.1 p = true := by
      intro u
      by_cases hu : ∃ c ∈ cs, c.2.history.take k = u
      · obtain ⟨c,hc,rfl⟩ := hu
        obtain ⟨p,hp,ok⟩ := h c hc
        refine ⟨p, fun d hd e => ⟨hp, ?_⟩⟩
        simpa only [if_pos e] using ok d hd
      · exact ⟨[], fun d hd e => False.elim (hu ⟨d,hd,e⟩)⟩
    exact ⟨fun u => Classical.choose (pick u), fun c hc =>
      Classical.choose_spec (pick _) c hc rfl⟩
  · rintro ⟨π,hπ⟩ c hc
    refine ⟨π (c.2.history.take k), (hπ c hc).1, ?_⟩
    intro d hd
    split
    · rename_i e
      rw [← e]
      exact (hπ d hd).2
    · rfl

/-- A single indistinguishable class suffices to rule out every policy. -/
theorem blocked (vs : List Variable) (cs : Cases) (k : Nat) (u : List String)
    (seen : u ∈ cs.map (fun c => c.2.history.take k))
    (h : (box vs).all (fun p => cs.any fun c =>
      c.2.history.take k == u && !accepts c.1 p) = true) : ¬ Works vs cs k := by
  rintro ⟨π,hπ⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp seen
  have bad := List.all_eq_true.mp h _ ((coverage _ _).mpr (hπ c hc).1)
  obtain ⟨d,hd,no⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true, beq_iff_eq] at no
  have ok := (hπ d hd).2
  rw [no.1] at ok
  simp [ok] at no

theorem works_mono {vs : List Variable} {cs : Cases} {k l : Nat}
    (le : k ≤ l) (h : Works vs cs k) : Works vs cs l := by
  obtain ⟨π,hπ⟩ := h
  refine ⟨fun u => π (u.take k), fun c hc => ?_⟩
  simpa only [List.take_take, Nat.min_eq_left le] using hπ c hc

theorem beforeObservation (t : Task) (cs : Cases) (all : cs.map Prod.fst = t.scenarios)
    (ne : cs ≠ []) : Works t.variables cs 0 ↔ ∃ p, (problem t).feasible () p := by
  constructor
  · rintro ⟨π,h⟩
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil cs ne
    refine ⟨π [], (h c hc).1, ?_⟩
    unfold safe
    rw [← all, List.all_map]
    exact List.all_eq_true.mpr fun d hd => (h d hd).2
  · rintro ⟨p,insideP,ok⟩
    unfold safe at ok
    rw [← all, List.all_map] at ok
    exact ⟨fun _ => p, fun c hc => ⟨insideP, List.all_eq_true.mp ok c hc⟩⟩

/-- The policy table is looked up by visible signals, never by scenario ID.
    Equality to the submitted actions checks the whole table, including order. -/
structure Action where
  scenario : String
  point : Point
  deriving FromJson, ToExpr, DecidableEq

elab "readActions " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Action)) with
  | .ok a => return toExpr a
  | .error msg => throwError "invalid actions: {msg}"

def respond (cs : Cases) (k : Nat) (actions : List Action) (u : List String) : Point :=
  match (cs.zip actions).find? (fun z => z.1.2.history.take k == u) with
  | some (_, a) => a.point
  | none => []

def outputs (cs : Cases) (k : Nat) (π : List String → Point) : List Action :=
  cs.map fun c => ⟨c.1.name, π (c.2.history.take k)⟩

theorem checkActions (vs : List Variable) (cs : Cases) (k : Nat) (a : List Action)
    (same : outputs cs k (respond cs k a) = a)
    (ok : (cs.all fun c =>
      let p := respond cs k a (c.2.history.take k)
      decide (p ∈ box vs) && accepts c.1 p) = true) :
    ∃ π, Admissible vs cs k π ∧ outputs cs k π = a := by
  refine ⟨respond cs k a, ?_, same⟩
  simpa only [Admissible, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, coverage] using ok

end ORProof.Semantics
