namespace ORProof.Auto
open StackMachine Regret

theorem sourceOptimal : typedGoal := by
  unfold typedGoal
  intro n a b
  stream_scalars 3
  stack_stream n with (fun i => registers [↑i, worst i a b, worst i b a]) steps 5
  all_goals try (solve | simp [registers,binary,bit,delta] at * <;> omega)
  stream_branch
  all_goals
    stream_return
    apply least (n := n) (a := a) (b := b)
    simp [binary,bit] at *
    omega

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel
end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.sourceOptimal
run_cmd ORProof.audit `ORProof.Auto.translation
run_cmd ORProof.audit `ORProof.Auto.checked
