import ORProof.StackMachine

/- Build a kernel proof of a deterministic run, retaining the actual events
   and final account. Nothing here depends on a problem, objective, procedure
   name or number of input cells. -/
namespace ORProof.Auto
open StackMachine

def Reaches (p : Program) (s : State) (post : List Cell → Prop) : Prop :=
  ∃ es t, Runs p s es t ∧ t.stack = [] ∧ ∃ ys, t.answer = some ys ∧ post ys

variable {p : Program} {s t : State} {post : List Cell → Prop}

theorem complete {claim : Report → Prop} (init : start p = some s)
    (execution : Reaches p s (fun ys => ∀ r : Report, r.answer = ys → claim r)) :
    ∃ r : Report, check p r = true ∧ claim r ∧
      ∀ other : Report, check p other = true → r = other := by
  obtain ⟨es,t,path,done,ys,result,spec⟩ := execution
  let r : Report := ⟨es,ys,t.account⟩
  have cert : Certified p r := ⟨s,t,init,path,done,result,rfl⟩
  exact ⟨r,(StackMachine.exact p r).mpr cert,spec r rfl,
    fun other h => StackMachine.unique cert ((StackMachine.exact p other).mp h)⟩

theorem advance {e : Event} (edge : step p s = some (e,t))
    (tail : Reaches p t post) : Reaches p s post := by
  obtain ⟨es,u,path,result⟩ := tail
  exact ⟨e::es,u,.cons edge path,result⟩

theorem finish {ys : List Cell} (empty : s.stack = [])
    (result : s.answer = some ys) (ok : post ys) : Reaches p s post :=
  ⟨[],s,.nil _,empty,ys,result,ok⟩

/- Expose a guard only along the active chain of pattern matches. The
   target change is checked by definitional equality. Rewriting an if
   requires a proof of its condition under the current path hypotheses. -/
open Lean Meta Elab Tactic in
private def exposeTest (depth : Nat) (lhs : Expr) : MetaM Expr := do
  let n+1 := depth | failure
  let v ← whnfHeadPred lhs (fun a => pure (!a.isAppOf ``ite))
  if v.isAppOf ``ite then return v
  let some name := v.getAppFn.constName? | failure
  let some info ← getMatcherInfo? name | failure
  let i := info.getFirstDiscrPos
  let args := v.getAppArgs
  let some x := args[i]? | failure
  return mkAppN v.getAppFn (args.set! i (← exposeTest n x))

open Lean Meta Elab Tactic in
elab "expose_test" : tactic => liftMetaTactic1 fun g => g.withContext do
  let some (_,l,r) := (← g.getType).eq? | failure
  g.change (← mkEq (← exposeTest 128 l) r)

macro "stack_edge" : tactic => `(tactic| (
  first
  | rfl
  | (repeat
       expose_test
       rw [if_pos]
       case hc => simp [binary, bit] <;> (first | omega | (split <;> omega))
     try rfl
     done)))

open Lean Elab Tactic in
elab "on_path " tac:tacticSeq : tactic => withMainContext do
  if (← getMainTarget).isAppOf ``Reaches then
    evalTactic tac

/-- Each round proves a concrete machine edge, finishes at a returned
    answer or splits a symbolic condition. The bound limits proof search,
    not execution. Exhaustion leaves an unproved reachability condition. -/
macro "stack_path " fuel:num : tactic => `(tactic| (
  intros
  apply complete
  · rfl
  iterate $fuel
    all_goals
      on_path
        first
        | (apply finish
           · rfl
           · rfl)
        | (apply advance
           · stack_edge
           conv => arg 2; simp [back, binary, bit, Counts.plus])
        | (split <;> try omega)
        | fail "stack_path: cannot prove the next edge or guard"
  all_goals
    first | intro r h | fail "stack_path: proof search exhausted before a verified return"
    rw [h]
    repeat apply Exists.intro
    constructor
    · rfl))

/-- Solve the remaining feasibility and comparison goals by linear arithmetic.
    An unresolved condition or witness is a failed proof, never a sample fallback. -/
macro "stack_linear " fuel:num : tactic => `(tactic| (
  stack_path $fuel
  all_goals
    try simp only [binary, Int.ofNat_eq_coe, Int.natCast_mul] at *
    repeat' first | apply And.intro | intro
    all_goals omega))

end ORProof.Auto

run_cmd ORProof.audit `ORProof.Auto.complete
run_cmd ORProof.audit `ORProof.Auto.advance
run_cmd ORProof.audit `ORProof.Auto.finish
