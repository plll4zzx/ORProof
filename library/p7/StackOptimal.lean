namespace ORProof.Auto
open StackMachine

theorem sourceOptimal : typedGoal := by
  unfold typedGoal
  stack_linear 28

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel
end ORProof.Auto

run_cmd ORProof.audit `ORProof.Auto.sourceOptimal
run_cmd ORProof.audit `ORProof.Auto.translation
run_cmd ORProof.audit `ORProof.Auto.checked
