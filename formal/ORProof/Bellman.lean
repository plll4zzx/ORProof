import ORProof.Audit
import Lean

/- A Bellman certificate is checked locally at every edge and state.
   The recovered path is optimal against all legal paths, including those
   not explored by the submitted policy. -/
namespace ORProof.Bellman
open Lean

structure Edge where
  src : String
  action : String
  dst : String
  gain : Int
  deriving DecidableEq, FromJson, ToExpr

abbrev Stage := List Edge
abbrev Row := List (String × Int × String)

structure Model where
  states : List String
  initial : String
  minimize : Bool
  scale : Nat
  stages : List Stage
  terminal : Row
  deriving ToExpr

def cell (r : Row) (s : String) := (r.lookup s).getD (0,"")

def value (r : Row) (s : String) := (cell r s).1

/-- Each step consumes one whole layer. The terminal value is counted exactly once. -/
inductive Run (terminal : Row) : List Stage → String → List Edge → Int → Prop where
  | stop (s) : Run terminal [] s [] (value terminal s)
  | step {edges rest e path v} (available : e ∈ (edges : Stage))
      (tail : Run terminal rest e.dst path v) :
      Run terminal (edges :: rest) e.src (e :: path) (e.gain + v)

theorem Run.length {t layers s path v} (h : Run t layers s path v) :
    path.length = layers.length := by
  induction h with
  | stop => rfl
  | step _ _ ih => simp [ih]

def pick (edges : Stage) (r : Row) (s : String) :=
  edges.find? (fun e => decide (e.src = s ∧ e.action = (cell r s).2))

def recover : List Stage → List Row → String → List Edge
  | edges :: rest, r :: rs, s =>
    match pick edges r s with
    | some e => e :: recover rest rs e.dst
    | none => []
  | _, _, _ => []

namespace Model

def beats (m : Model) (a b : Int) : Prop := if m.minimize then a ≤ b else b ≤ a

instance (m : Model) (a b : Int) : Decidable (m.beats a b) := by
  unfold beats
  split <;> infer_instance

def tight (edges : Stage) (r q : Row) (s : String) :=
  match pick edges r s with
  | some e => decide (e ∈ edges ∧ e.src = s ∧ value r s = e.gain + value q e.dst)
  | none => false

def validEdge (m : Model) (r q : Row) (e : Edge) :=
  decide (e.src ∈ m.states ∧ e.dst ∈ m.states ∧
    m.beats (value r e.src) (e.gain + value q e.dst))

def check (m : Model) : List Stage → List Row → Bool
  | [], [r] => decide (r = m.terminal)
  | edges :: rest, r :: q :: rs =>
    decide (r.map Prod.fst = m.states) && edges.all (m.validEdge r q) &&
      m.states.all (tight edges r q) && m.check rest (q :: rs)
  | _, _ => false

def Optimal (m : Model) (layers : List Stage) (s : String) (path : List Edge) (v : Int) :=
  Run m.terminal layers s path v ∧
  ∀ other cost, Run m.terminal layers s other cost → m.beats v cost

theorem sound (m : Model) {layers r rs} (ok : m.check layers (r :: rs) = true)
    {s} (hs : s ∈ m.states) :
    m.Optimal layers s (recover layers (r :: rs) s) (value r s) := by
  induction layers generalizing r rs s with
  | nil =>
    cases rs with
    | cons => simp [check] at ok
    | nil =>
      simp [check] at ok
      subst r
      refine ⟨Run.stop s, ?_⟩
      intro path cost h
      cases h
      simp [beats]
  | cons edges rest ih =>
    cases rs with
    | nil => simp [check] at ok
    | cons q rs =>
      simp only [check, Bool.and_eq_true] at ok
      obtain ⟨⟨⟨_,bounds⟩,choices⟩,tail⟩ := ok
      have allEdges := fun (e : Edge) (he : e ∈ edges) => of_decide_eq_true (show decide
        (e.src ∈ m.states ∧ e.dst ∈ m.states ∧
         m.beats (value r e.src) (e.gain + value q e.dst)) = true from
         List.all_eq_true.mp bounds e he)
      constructor
      · have selected := List.all_eq_true.mp choices s hs
        unfold tight at selected
        cases h : pick edges r s with
        | none => simp [h] at selected
        | some e =>
          simp only [h, decide_eq_true_eq] at selected
          obtain ⟨mem,src,eq⟩ := selected
          have valid := (ih tail (allEdges e mem).2.1).1
          rw [recover, h, eq]
          exact src ▸ Run.step mem valid
      · intro path cost h
        cases h with
        | step mem run =>
          obtain ⟨_,dst,ineq⟩ := allEdges _ mem
          have opt := (ih tail dst).2 _ _ run
          unfold beats at ineq opt ⊢
          cases h : m.minimize <;> simp [h] at ineq opt ⊢ <;> omega

/-- The same certificate supplies an optimal continuation from every state,
    including states not visited by the submitted initial path. -/
theorem suffixOptimal (m : Model) {layers rows} (ok : m.check layers rows = true)
    (k : Nat) (hk : k ≤ layers.length) :
    ∃ r rs, rows.drop k = r :: rs ∧ ∀ s ∈ m.states,
      m.Optimal (layers.drop k) s (recover (layers.drop k) (rows.drop k) s) (value r s) := by
  induction k generalizing layers rows with
  | zero =>
    cases rows with
    | nil => cases layers <;> simp [check] at ok
    | cons r rs => exact ⟨r,rs,rfl,fun _ hs => m.sound ok hs⟩
  | succ k ih =>
    cases layers with
    | nil => simp at hk
    | cons edges rest =>
      cases rows with
      | nil => simp [check] at ok
      | cons r rs =>
        cases rs with
        | nil => simp [check] at ok
        | cons q rs =>
          simp only [check, Bool.and_eq_true] at ok
          exact ih ok.2 (Nat.le_of_succ_le_succ hk)

end Model

structure Certificate where
  rows : List Row
  path : List Edge
  scale : Nat
  value : Int × Int
  deriving FromJson, ToExpr

def Certificate.score (c : Certificate) (m : Model) := ORProof.Bellman.value (c.rows.headD []) m.initial

def Model.accept (m : Model) (c : Certificate) :=
  decide (m.initial ∈ m.states ∧ 0 < m.scale ∧ c.scale = m.scale) &&
  m.check m.stages c.rows &&
  decide (c.path = recover m.stages c.rows m.initial) &&
  decide (0 < c.value.2 ∧ c.value.1 * m.scale = c.score m * c.value.2)

theorem Model.correct {m : Model} {c : Certificate} (ok : m.accept c = true) :
    m.Optimal m.stages m.initial c.path (c.score m) ∧
    c.path.length = m.stages.length ∧ 0 < c.value.2 ∧ c.value.1 * m.scale = c.score m * c.value.2 := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨start,_⟩,verified⟩,path⟩,price⟩ := ok
  have optimal : m.Optimal m.stages m.initial c.path (c.score m) := by
    rw [path]
    unfold Certificate.score
    cases h : c.rows with
    | nil =>
      rw [h] at verified
      cases w : m.stages <;> simp [w,Model.check] at verified
    | cons r rs =>
      rw [h] at verified
      exact m.sound verified start
  exact ⟨optimal,optimal.1.length,price⟩

/- Decode the original stage graph independently of the proposed table.
   An integer in the model denotes that many 1/scale units. -/
private def amount (x : Json) (scale : Nat) : Except String Int := do
  if let .num _ := x then return (← fromJson? (α := Int) x) * scale
  let [n,d] ← x.getObjValAs? (List Int) "rat" | throw "expected rational"
  if d == 0 then throw "zero denominator"
  let units := n * (scale : Int) / d
  unless units * d == n * scale do throw "inexact unit"
  return units

private def decode (raw : Json) (scale : Nat) : Except String Model := do
  let m ← raw.getObjVal? "model"
  unless (← raw.getObjValAs? String "schema") == "orproof.scope.v1" &&
      (← m.getObjValAs? String "kind") == "recurrence" &&
      (← m.getObjValAs? String "recovery") == "actions" do throw "wrong model"
  let states ← m.getObjValAs? (List String) "states"
  let initial ← m.getObjValAs? String "initial"
  unless decide states.Nodup && states.contains initial && scale > 0 do throw "invalid states or scale"
  let sense ← m.getObjValAs? String "direction"
  unless sense == "minimize" || sense == "maximize" do throw "invalid direction"
  let t ← m.getObjVal? "terminal"
  unless (← t.getObj?).size == states.length do throw "terminal domain mismatch"
  let terminal : Row ← states.mapM fun s => do
    return (s, ← amount (← t.getObjVal? s) scale, "")
  let stages : List Stage ← (← m.getObjValAs? (List (List Json)) "stages").mapM fun layer => do
    let edges : Stage ← layer.mapM fun edge => do
      let a ← edge.getObjValAs? String "action"
      if a.isEmpty then throw "empty action"
      return ⟨← edge.getObjValAs? String "state", a, ← edge.getObjValAs? String "next",
        ← amount (← edge.getObjVal? "reward") scale⟩
    unless decide (edges.map (fun e => (e.src,e.action))).Nodup do throw "ambiguous action"
    return edges
  if stages.isEmpty then throw "empty horizon"
  return ⟨states,initial,sense == "minimize",scale,stages,terminal⟩

private def claim (raw : Json) (scale : Nat) : Except String (List String × Int) := do
  return (← raw.getObjValAs? (List String) "actions", ← amount (← raw.getObjVal? "value") scale)

elab "readStageModel " raw:str scale:num : term => do
  match Json.parse raw.getString >>= (decode · scale.getNat) with
  | .ok m => return toExpr m
  | .error e => throwError e

elab "readStageClaim " raw:str scale:num : term => do
  match Json.parse raw.getString >>= (claim · scale.getNat) with
  | .ok c => return toExpr c
  | .error e => throwError e

elab "readCertificate " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Certificate)) with
  | .ok c => return toExpr c
  | .error e => throwError e

end ORProof.Bellman
