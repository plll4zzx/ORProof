import ORProof.Semantics

namespace ORProof.Semantics
open Lean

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
