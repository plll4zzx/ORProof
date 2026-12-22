namespace ORProof.Location
open StackMachine

/-- Choosing the closest allowed coordinate to the first customer gives a
    two-approximation for two customers, even if both are outside the interval. -/
theorem projection (a b lo hi : Int) (bounds : lo ≤ hi) :
    let x := min (max a lo) hi
    (lo ≤ x ∧ x ≤ hi) ∧
    ∀ y : Int, lo ≤ y ∧ y ≤ hi →
      0 ≤ max (max (y-a) (a-y)) (max (y-b) (b-y)) ∧
      1 * max (max (x-a) (a-x)) (max (x-b) (b-x)) ≤
      2 * max (max (y-a) (a-y)) (max (y-b) (b-y)) := by
  intro x
  refine ⟨by omega, ?_⟩
  intro y feasible
  have near : max (x-y) (y-x) ≤ max (a-y) (y-a) := by omega
  omega

theorem sourceRatio : typedGoal := by
  intro a b m
  let x := min (max a 0) 7
  let f : Frame := {proc := 0, pc := 0, locals := []}
  let s : State := {stack := [f], account := {calls := [1]}}
  have result : ∃ e t, step m s = some (e,t) ∧ t.stack = [] ∧ t.answer = some [[x]] :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨e,t,edge,done,answer⟩ := result
  let r : Report := ⟨[e],[[x]],t.account⟩
  have cert : Certified m r := ⟨s,t,rfl,.cons edge (.nil _),done,answer,rfl⟩
  obtain ⟨bounds,ratio⟩ := projection a b 0 7 (by decide)
  exact ⟨r,(StackMachine.exact m r).mpr cert,⟨x,rfl,bounds,ratio⟩,
    fun other h => StackMachine.unique cert ((StackMachine.exact m other).mp h)⟩

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel
end ORProof.Location

run_cmd ORProof.audit `ORProof.Location.projection
run_cmd ORProof.audit `ORProof.Location.sourceRatio
run_cmd ORProof.audit `ORProof.Location.translation
run_cmd ORProof.audit `ORProof.Location.checked
