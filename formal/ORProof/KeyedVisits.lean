import ORProof.KeyedDomain

namespace ORProof.Keyed
open Lean ORProof.Semantics

abbrev Scope := List (String × String × Nat)

structure Visit where
  path : String
  field : String
  bindings : Scope
  copies : Nat
  fixed : Option Nat
  hits : List (Nat × Nat)
  deriving FromJson, ToExpr, DecidableEq

elab "readVisits " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Visit)) with
  | .ok rows => return toExpr rows
  | .error e => throwError e

private def locals (scope : Scope) : List (String × Nat) :=
  scope.reverse.map fun (x,_,i) => (x,i)

private def keep (s : Model) (scope : Scope) (op : String) (a : Expr)
    (envs : List Context) : Option (List Context) :=
  envs.filterM fun env => do
    let v ← eval s.axes env (locals scope) a
    return if op == "and" || op == "forall" then v != 0 else v != 1

private def tick (k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k,1)]
  | (x,n) :: xs =>
    if k < x then (k,1) :: (x,n) :: xs
    else if k == x then (x,n+1) :: xs else (x,n) :: tick k xs

/-- Propagate the reached contexts, retaining skipped occurrences with an empty histogram.
    A dynamic index uses two differences per slot or one strict test for an empty layout. -/
private def visits (s : Model) (path : String) (scope : Scope)
    (envs : List Context) (copies : Nat) : Expr → Option (List Visit)
  | .lit _ | .ref _ => some []
  | .read op name key => do
    let (_, slots) ← s.layout.lookup name
    let fixed := match key with
      | .lit v => some v.num.toNat
      | .ref x => (locals scope).lookup x
      | _ => none
    let factor := if fixed.isSome then 1 else max 1 (2 * slots.length)
    let inner ← visits s (path ++ "/2") scope envs (copies * factor) key
    if op == "has" then return inner
    guard (op == "get")
    let hits ← envs.foldlM (fun counts env => do
      let k ← eval s.axes env (locals scope) key
      guard (k.den == 1 && k.num ≥ 0 && slots.contains k.num.toNat)
      return tick k.num.toNat counts) []
    return inner ++ [⟨path, name, scope, copies, fixed, hits⟩]
  | .binary op a b => do
    let left ← visits s (path ++ "/1") scope envs copies a
    let right ← if op == "and" || op == "or" then keep s scope op a envs else some envs
    return left ++ (← visits s (path ++ "/2") scope right copies b)
  | .fold op x axis body => do
    let keys ← s.axes.lookup axis
    let (_, rows) ← keys.foldlM (fun (active, rows) k => do
      let bound := scope ++ [(x, axis, k)]
      let found ← visits s (path ++ "/3") bound active copies body
      let rest ← if op == "forall" || op == "exists" then keep s bound op body active else some active
      return (rest, rows ++ found)) (envs, ([] : List Visit))
    return rows

/-- Assumptions are checked once. Constraints and objective see the entire decision box. -/
def visitTable (s : Model) : Option (List Visit) := do
  let envs ← (box (vars s)).mapM fun p => do
    return (← bindPoint false s.choices p) ++ s.inputs
  let pre ← s.assumptions.zipIdx.mapM fun (a,i) =>
    visits s ("/assumptions/" ++ toString i) [] [s.inputs] 1 a
  let tests ← s.constraints.zipIdx.mapM fun (a,i) =>
    visits s ("/constraints/" ++ toString i) [] envs 1 a
  return pre.flatten ++ tests.flatten ++ (← visits s "/objective" [] envs 1 s.objective)

def checkedKeys (s : Model) (rows : List Visit) : Bool :=
  rows.all fun r => match s.layout.lookup r.field with
    | none => false
    | some (_, slots) => r.hits.all fun h => decide (h.1 ∈ slots ∧ 0 < h.2)

theorem present {s : Model} {rows : List Visit} (ok : checkedKeys s rows = true)
    (r : Visit) (hr : r ∈ rows) (k n : Nat) (hk : (k,n) ∈ r.hits) :
    ∃ a ks, s.layout.lookup r.field = some (a,ks) ∧ k ∈ ks ∧ 0 < n := by
  have h := List.all_eq_true.mp ok r hr
  cases e : s.layout.lookup r.field with
  | none => simp [e] at h
  | some entry =>
    obtain ⟨a,ks⟩ := entry
    simp only [e, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨a,ks,rfl,h (k,n) hk⟩

end ORProof.Keyed
