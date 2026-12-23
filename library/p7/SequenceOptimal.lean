namespace ORProof.Auto
open StackMachine

/- A scalar loop may exit into a fresh header. Dispatch on the actual
   instruction at that exit. Each invocation of scalar_header establishes
   a new initial invariant and uses the existing ranked back-edge rule. -/
open Lean Meta Elab Tactic in
elab "sequence_exit" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``From 3 do throwError "expected a loop continuation"
  let args := goal.getAppArgs
  let op ← whnf (← mkAppM ``instruction #[args[0]!,args[1]!])
  unless op.isAppOf ``Option.some do throwError "missing continuation"
  let inst ← whnf op.appArg!
  if inst.isAppOf ``Instr.loop then
    evalTactic (← `(tactic| scalar_header))
  else
    evalTactic (← `(tactic| (
      refine returning ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl⟩) ?_
      intro r answer
      rw [answer]
      repeat apply Exists.intro
      constructor
      · rfl)))

local macro_rules
  | `(tactic| stream_return) => `(tactic| sequence_exit)

theorem sourceOptimal : typedGoal := by
  unfold typedGoal
  intros
  scalar_while
  all_goals
    simp [binary,bit,Int.ofNat_eq_coe] at *
    repeat' first | apply And.intro | (intro) | omega

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel
end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.sourceOptimal
run_cmd ORProof.audit `ORProof.Auto.translation
run_cmd ORProof.audit `ORProof.Auto.checked
