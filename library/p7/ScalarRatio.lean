namespace ORProof.Auto
open StackMachine
theorem sourceRatio : typedGoal := by
  unfold typedGoal
  intros
  scalar_while
  all_goals
    simp [binary,bit,Int.ofNat_eq_coe] at *
    repeat' first | apply And.intro | (intro) | omega

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel
end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.sourceRatio
run_cmd ORProof.audit `ORProof.Auto.translation
run_cmd ORProof.audit `ORProof.Auto.checked
