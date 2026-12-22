namespace ORProof.Auto
open StackMachine Regret

theorem sourceOptimal : typedGoal := by
  unfold typedGoal
  intro n a b
  stream_scalars 4
  stack_stream n with (fun i => registers [↑i, worst i a b, 0, 0]) steps 3
  · simp [registers,binary,bit,extend] at *; omega
  · simp [registers,binary,bit,extend] at *; omega
  stack_stream n with (fun i => registers [↑n, worst n a b, worst i b a, ↑i]) steps 3
  · simp [registers,binary,bit,extend] at *; omega
  · simp [registers,binary,bit,extend] at *; omega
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
