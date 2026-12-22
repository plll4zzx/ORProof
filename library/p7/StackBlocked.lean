import ORProof.StackPaths

namespace ORProof.AllActions
open StackMachine StackPaths

/-- A witness lists child positions in the actual execution tree.
    A missing child is an invalid witness, never proof of a blocked step. -/
def stuck (p : Program) : List Nat → State → Bool
  | [], s => (view p true s).isNone
  | i::tail, s =>
    match view p true s with
    | some (.inr es) =>
      match es[i]? with
      | some e => stuck p tail e.2
      | none => false
    | _ => false

theorem notClosed {p : Program} {s : State} {path : List Nat} {depth : Nat}
    (bad : stuck p path s = true) : ¬ Closed p true depth s := by
  intro tree
  induction tree generalizing path with
  | done h => cases path <;> simp [stuck,h] at bad
  | @more _ es _ h _ _ ih =>
    cases path with
    | nil => simp [stuck,h] at bad
    | cons i tail =>
      cases hit : es[i]? with
      | none => simp [stuck,h,hit] at bad
      | some e =>
        have mem : e ∈ es := List.mem_of_getElem? hit
        exact ih e mem (path := tail) (by simpa [stuck,h,hit] using bad)

end ORProof.AllActions

run_cmd ORProof.audit `ORProof.AllActions.notClosed
