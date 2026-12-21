import ORProof.VectorTask

namespace ORProof.VectorTask
open ORProof.Semantics

/-- One source occurrence, including occurrences behind an untaken guard.
    A position points to the index, divisor or extent, not to the parent operator. -/
structure Site where
  path : String
  rule : String
  guards : List (String × String)
  reached : Nat
  deriving DecidableEq, Repr

private abbrev Binding := Point × List Int

/-- Propagate the entire set of reached bindings down the source tree. No feasible
    point filter is applied. Empty sets still produce rows for the skipped syntax.
    This is used alongside ModelDomain, not as a substitute for total evaluation. -/
private def sites (s : Model) (pos : String) (gs : List (String × String))
    (envs : List Binding) : Tree → Option (List Site)
  | .lit _ | .global _ | .localIdx _ => some []
  | .binary op a b => do
    let left := pos ++ "/1"
    let right := pos ++ "/2"
    let ls ← sites s left gs envs a
    if op == "and" || op == "or" then
      let keep ← envs.filterM fun (p, locals) => do
        let x ← eval s p locals a
        return if op == "and" then x != 0 else x != 1
      let test := if op == "and" then "true" else "false"
      return ls ++ (← sites s right (gs ++ [(test, left)]) keep b)
    let rs ← sites s right gs envs b
    let own := match op with
      | "at" => [Site.mk right "index" gs envs.length]
      | "ceil_div" => [Site.mk right "positive_divisor" gs envs.length]
      | _ => []
    return ls ++ rs ++ own
  | .fold op n body fallback => do
    let size := pos ++ "/2"
    let ns ← sites s size gs envs n
    let counts ← envs.mapM fun (p, locals) => do
      let k ← eval s p locals n
      guard (0 ≤ k)
      return ((p, locals), k.toNat)
    let bindings := counts.flatMap fun ((p, locals), k) =>
      (List.range k).map fun i => (p, Int.ofNat i :: locals)
    let bs ← sites s (pos ++ "/3") (gs ++ [("each", size)]) bindings body
    let rule := if op == "sum" then "zero" else "default"
    let rows := ns ++ [Site.mk size rule gs envs.length] ++ bs
    if op == "sum" then return rows
    let empty := counts.filterMap fun (e, k) => if k == 0 then some e else none
    return rows ++ (← sites s (pos ++ "/4") (gs ++ [("empty", size)]) empty fallback)

/-- Assumptions and the reference are checked once at binding time. -/
def domainSites (s : Model) : Option (List Site) := do
  let fixed : List Binding := [([], [])]
  let points := (box (variables s)).map fun p => (p, [])
  let assumptions ← s.assumptions.zipIdx.mapM fun (t, i) =>
    sites s ("/assumptions/" ++ toString i) [] fixed t
  let bound ← match s.bound with
    | none => pure []
    | some t => sites s "/contract/guarantees/0/bound" [] fixed t
  let constraints ← s.constraints.zipIdx.mapM fun (t, i) =>
    sites s ("/constraints/" ++ toString i) [] points t
  let cost ← sites s "/objective" [] points s.objective
  return assumptions.flatten ++ bound ++ constraints.flatten ++ cost

/-- The quantified statement is about every point of the declared box, independently
    of the arity and binder names used by a particular code generator. -/
theorem totalDomain {s : Model} {v : Int} (h : dominates s v = true) :
    ∀ p, inside (variables s) p → ModelDomain s p := by
  intro p hp
  have found := List.all_eq_true.mp h p ((coverage _ _).mpr hp)
  cases he : evaluate s p with
  | none => simp [he] at found
  | some _ => exact evaluateDomain he

end ORProof.VectorTask
