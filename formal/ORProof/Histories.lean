import ORProof.Audit
import Lean

/- A deterministic policy can distinguish two histories only by signals
   released at or before the corresponding commitment. -/
namespace ORProof.Histories
open Lean

abbrev Env := List (String × Int)
abbrev Score := List Int

structure Choice where
  name : String
  stage : Nat
  values : List Int
  deriving FromJson, ToExpr, DecidableEq

structure World where
  signals : Env
  mass : Int × Int
  deriving ToExpr

structure Key where
  choice : Choice
  visible : Env
  deriving DecidableEq, ToExpr, FromJson

abbrev Policy := Key → Int

inductive Term where
  | lit (n d : Int)
  | ref (name : String)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | low (a b : Term)
  | high (a b : Term)
  deriving ToExpr

/-- Positive, assignment-independent units, also for mixed rational comparisons. -/
def Term.unit : Term → Int
  | .lit _ d => d
  | .ref _ => 1
  | .add a b | .sub a b | .mul a b | .low a b | .high a b => a.unit * b.unit

def Term.eval (env : Env) : Term → Int
  | .lit n _ => n
  | .ref name => (env.lookup name).getD 0
  | .add a b => a.eval env * b.unit + b.eval env * a.unit
  | .sub a b => a.eval env * b.unit - b.eval env * a.unit
  | .mul a b => a.eval env * b.eval env
  | .low a b => min (a.eval env * b.unit) (b.eval env * a.unit)
  | .high a b => max (a.eval env * b.unit) (b.eval env * a.unit)

structure Goal where
  minimize : Bool
  term : Term
  deriving ToExpr

structure Model where
  release : List (String × Nat)
  choices : List Choice
  worlds : List World
  goals : List Goal
  expected : Bool
  complete : Bool
  deriving ToExpr

def unique : List Key → List Key
  | [] => []
  | k :: ks => k :: (unique ks).filter (fun a => decide (a ≠ k))

theorem unique_mem {k : Key} {ks : List Key} : k ∈ unique ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [unique]
  | cons a ks ih =>
    by_cases h : k = a <;> simp [unique,h,ih]

namespace Model

def key (m : Model) (d : Choice) (w : World) : Key :=
  ⟨d, w.signals.filter (fun kv => decide ((m.release.lookup kv.1).getD (d.stage+1) ≤ d.stage))⟩

def keys (m : Model) :=
  unique (m.choices.flatMap fun d => m.worlds.map (m.key d))

def Legal (m : Model) (π : Policy) := ∀ k ∈ m.keys, π k ∈ k.choice.values

theorem causal (m : Model) (π : Policy) (d : Choice) (a b : World)
    (h : (m.key d a).visible = (m.key d b).visible) :
    π (m.key d a) = π (m.key d b) := congrArg π (congrArg (Key.mk d) h)

theorem released (m : Model) (d : Choice) (w : World) (entry : String × Int)
    (seen : entry ∈ (m.key d w).visible) :
    ∃ t, m.release.lookup entry.1 = some t ∧ t ≤ d.stage := by
  have valid := of_decide_eq_true (List.mem_filter.mp seen).2
  cases e : m.release.lookup entry.1 with
  | none => simp [e] at valid; omega
  | some t => exact ⟨t,rfl,by simpa [e] using valid⟩

def act (m : Model) (π : Policy) (w : World) : Env :=
  m.choices.map fun d => (d.name, π (m.key d w))

def trace (m : Model) (π : Policy) := m.worlds.map (m.act π)

def massUnit (m : Model) := m.worlds.foldl (fun n w => n * w.mass.2) (1 : Int)

def units (m : Model) := m.goals.map fun g => g.term.unit * (if m.expected then m.massUnit else 1)

def weight (m : Model) (w : World) := w.mass.1 * (m.massUnit / w.mass.2)

def valid (m : Model) : Bool :=
  !m.worlds.isEmpty && !m.goals.isEmpty && !m.choices.isEmpty &&
  m.units.all (fun u => decide (0 < u)) &&
  (m.worlds.all fun w => decide (0 < w.mass.2 ∧ 0 ≤ w.mass.1 ∧
    m.weight w * w.mass.2 = w.mass.1 * m.massUnit)) &&
  (!m.expected || (m.worlds.map m.weight).sum == m.massUnit)

def aggregate (m : Model) (rows : List Env) (g : Goal) : Int :=
  let costs := (m.worlds.zip rows).map fun (w,r) =>
    let v := g.term.eval (w.signals ++ r)
    let loss := if g.minimize then v else -v
    if m.expected then m.weight w * loss else loss
  if m.expected then costs.sum else costs.foldl max (costs.headD 0)

def score (m : Model) (π : Policy) := m.goals.map (m.aggregate (m.trace π))

end Model

def tables : List Key → List (List Int)
  | [] => [[]]
  | k :: ks => k.choice.values.flatMap fun v => (tables ks).map (v :: ·)

def read : List Key → List Int → Policy
  | k :: ks, v :: vs, a => if a = k then v else read ks vs a
  | _, _, _ => 0

theorem legal_table {ks : List Key} {vs : List Int} (h : vs ∈ tables ks) :
    ∀ k ∈ ks, read ks vs k ∈ k.choice.values := by
  induction ks generalizing vs with
  | nil => simp
  | cons k ks ih =>
    simp only [tables, List.mem_flatMap, List.mem_map] at h
    obtain ⟨v,hv,tail,ht,rfl⟩ := h
    intro a ha
    by_cases eq : a = k
    · subst a; simpa [read] using hv
    · simp only [read, if_neg eq]
      exact ih ht a ((List.mem_cons.mp ha).resolve_left eq)

theorem tabulate (ks : List Key) (π : Policy) (ok : ∀ k ∈ ks, π k ∈ k.choice.values) :
    ks.map π ∈ tables ks ∧ ∀ k ∈ ks, read ks (ks.map π) k = π k := by
  induction ks with
  | nil => simp [tables]
  | cons k ks ih =>
    obtain ⟨mem,agree⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    constructor
    · simp only [tables, List.mem_flatMap, List.mem_map]
      exact ⟨π k,ok k List.mem_cons_self,ks.map π,mem,rfl⟩
    · intro a ha
      by_cases eq : a = k
      · subst a; simp [read]
      · simp only [List.map_cons, read, if_neg eq]
        exact agree a ((List.mem_cons.mp ha).resolve_left eq)

namespace Model

def run (m : Model) (vs : List Int) := read m.keys vs

def image (m : Model) := (tables m.keys).map fun vs => m.score (m.run vs)

theorem coverage (m : Model) (π : Policy) (ok : m.Legal π) :
    m.score π ∈ m.image := by
  obtain ⟨mem,agree⟩ := tabulate m.keys π ok
  refine List.mem_map.mpr ⟨_,mem,?_⟩
  have eq : m.trace (m.run (m.keys.map π)) = m.trace π := by
    apply List.map_congr_left
    intro w hw
    apply List.map_congr_left
    intro d hd
    exact congrArg (Prod.mk d.name) (agree (m.key d w) (by
      simp only [keys, unique_mem, List.mem_flatMap, List.mem_map]
      exact ⟨d,hd,w,hw,rfl⟩))
  simp only [score,eq]

theorem attainable (m : Model) {s : Score} (h : s ∈ m.image) :
    ∃ π, m.Legal π ∧ m.score π = s := by
  obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp h
  exact ⟨m.run vs,legal_table hv,rfl⟩

end Model

def weak : Score → Score → Bool
  | [], [] => true
  | a::as, b::bs => decide (a ≤ b) && weak as bs
  | _, _ => false

def dominates (a b : Score) := weak a b && a != b

structure Answer where
  table : List Int
  outcomes : List Env
  value : List (Int × Int)
  deriving ToExpr, FromJson

namespace Model

def loss (m : Model) (a : Answer) := m.score (m.run a.table)

/-- Compare, without division, the submitted objective in its original
    direction with each exact integer loss in the model's units. -/
def priced : List Goal → List Int → Score → List (Int × Int) → Bool
  | [], [], [], [] => true
  | g::gs, u::us, h::hs, (n,d)::vs =>
    decide (0 < d ∧ (if g.minimize then n else -n) * u = h * d) && priced gs us hs vs
  | _, _, _, _ => false

def Efficient (m : Model) (v : Score) : Prop :=
  ∀ π, m.Legal π → dominates (m.score π) v = false

def selected (m : Model) (a : Answer) : Bool :=
  decide (a.table ∈ tables m.keys) && decide (a.outcomes = m.trace (m.run a.table)) &&
  priced m.goals m.units (m.loss a) a.value &&
  m.image.all (fun w => !dominates w (m.loss a)) &&
  (m.goals.length != 1 || m.image.all (weak (m.loss a)))

def check (m : Model) (ans : List Answer) :=
  m.valid && !ans.isEmpty && ans.all m.selected &&
    (!m.complete || m.image.all fun v => ans.any fun a => weak (m.loss a) v)

structure Correct (m : Model) (a : Answer) : Prop where
  legal : m.Legal (m.run a.table)
  outputs : a.outcomes = m.trace (m.run a.table)
  prices : priced m.goals m.units (m.loss a) a.value = true
  efficient : m.Efficient (m.loss a)
  optimal : m.goals.length = 1 → ∀ π, m.Legal π → weak (m.loss a) (m.score π) = true

theorem sound {m : Model} {ans : List Answer} (h : m.check ans = true) :
    ∀ a ∈ ans, m.Correct a := by
  intro a ha
  simp only [check, Bool.and_eq_true] at h
  have ok := List.all_eq_true.mp h.1.2 a ha
  simp only [selected, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨allowed, trace⟩, price⟩, good⟩, best⟩ := ok
  refine ⟨legal_table allowed, trace, price, ?_, ?_⟩
  · intro π hp
    simpa using List.all_eq_true.mp good _ (m.coverage π hp)
  · intro one π hp
    simp only [one, bne_self_eq_false, Bool.false_or] at best
    exact List.all_eq_true.mp best _ (m.coverage π hp)

/-- Equality of the returned set and the undominated image, allowing ties.
    This statement is unavailable when the request asks for just one point. -/
theorem frontier {m : Model} {ans : List Answer} (h : m.check ans = true)
    (full : m.complete = true) (v : Score) :
    (∃ a ∈ ans, m.loss a = v) ↔ (∃ π, m.Legal π ∧ m.score π = v) ∧ m.Efficient v := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    have ok := sound h a ha
    exact ⟨⟨_,ok.legal,rfl⟩,ok.efficient⟩
  · rintro ⟨⟨π,hp,rfl⟩,best⟩
    have cov := (Bool.and_eq_true _ _).mp h |>.2
    simp only [full,Bool.not_true,Bool.false_or] at cov
    obtain ⟨a,ha,le⟩ := List.any_eq_true.mp (List.all_eq_true.mp cov _ (m.coverage π hp))
    refine ⟨a,ha,?_⟩
    have no := best _ (sound h a ha).legal
    change dominates (m.loss a) _ = false at no
    simpa [dominates,le] using no

end Model


/- Decode the original model and submitted policy rows in Lean. The Python
   search does not supply partitions, objective code, or the probability law
   to the checker. JSON elaboration remains part of the trusted boundary. -/
private def entries (obj : Json) : Except String (List (String × Json)) := do
  return ((← obj.getObj?).fold (fun rest k v => (k,v) :: rest) []).reverse

private def signals (obj : Json) : Except String Env := do
  (← entries obj).mapM fun (k,v) => do return (k, ← fromJson? v)

private def rational (x : Json) : Except String (Int × Int) := do
  if let .num _ := x then return (← fromJson? x, 1)
  let [n,d] ← x.getObjValAs? (List Int) "rat" | throw "expected fraction"
  if d == 0 then throw "zero denominator"
  return if d < 0 then (-n,-d) else (n,d)

private partial def expression (names : List String) (x : Json) : Except String Term := do
  match x with
  | .str k =>
    if k ∉ names then throw "unknown name"
    return .ref k
  | .arr #[.str op, left, right] =>
    let a ← expression names left
    let b ← expression names right
    match op with
    | "+" => return .add a b
    | "-" => return .sub a b
    | "*" => return .mul a b
    | "min" => return .low a b
    | "max" => return .high a b
    | _ => throw "unknown operation"
  | _ =>
    let (n,d) ← rational x
    return .lit n d

private def decode (raw : Json) : Except String Model := do
  let m ← raw.getObjVal? "model"
  unless (← raw.getObjValAs? String "schema") == "orproof.scope.v1" &&
      (← m.getObjValAs? String "kind") == "histories" do throw "wrong schema"
  let release : List (String × Nat) ← (← entries (← m.getObjVal? "observations")).mapM
    fun (k,t) => do return (k, ← fromJson? t)
  let choices : List Choice ← (← entries (← m.getObjVal? "decisions")).mapM fun (k,d) => do
    unless ← d.getObjValAs? Bool "irrevocable" do throw "revocable choice"
    let values ← d.getObjValAs? (List Int) "values"
    unless !values.isEmpty && decide values.Nodup do throw "invalid domain"
    return ⟨k, ← d.getObjValAs? Nat "stage", values⟩
  let names := release.map Prod.fst ++ choices.map Choice.name
  unless decide names.Nodup && !release.isEmpty do throw "invalid names"
  let expected ← match ← m.getObjValAs? String "aggregation" with
    | "expectation" => pure true
    | "worst_case" => pure false
    | _ => throw "unknown aggregation"
  unless (← m.getObjValAs? String "adversary") == (if expected then "none" else "listed_histories")
    do throw "wrong adversary"
  let worlds : List World ← (← m.getObjValAs? (List Json) "histories").mapM fun w => do
    let env ← signals (← w.getObjVal? "values")
    unless env.map Prod.fst == release.map Prod.fst do throw "wrong signal set"
    let mass ← if expected then rational (← w.getObjVal? "probability") else pure (1,1)
    return ⟨env,mass⟩
  let goals : List Goal ← (← m.getObjValAs? (List Json) "objectives").mapM fun g => do
    let sense ← g.getObjValAs? String "direction"
    unless sense == "minimize" || sense == "maximize" do throw "wrong direction"
    return ⟨sense == "minimize", ← expression names (← g.getObjVal? "term")⟩
  let request ← m.getObjValAs? String "request"
  let order ← m.getObjValAs? String "order"
  if goals.length == 1 then
    unless order == "scalar" && request == "optimum" do throw "wrong scalar request"
  else
    unless order == "pareto" && (request == "efficient_point" || request == "complete_front")
      do throw "wrong vector request"
  return ⟨release,choices,worlds,goals,expected,request != "efficient_point"⟩

private def submitted (raw : Json) : Except String (List (List Env)) := do
  (← raw.getObjValAs? (List (List Json)) "policies").mapM (fun rows => rows.mapM signals)

elab "readHistories " raw:str : term => do
  match Json.parse raw.getString >>= decode with
  | .ok m => return toExpr m
  | .error e => throwError e

elab "readSubmitted " raw:str : term => do
  match Json.parse raw.getString >>= submitted with
  | .ok rows => return toExpr rows
  | .error e => throwError e

elab "readAnswers " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Answer)) with
  | .ok rows => return toExpr rows
  | .error e => throwError e

elab "readKeys " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Key)) with
  | .ok ks => return toExpr ks
  | .error e => throwError e

end ORProof.Histories
