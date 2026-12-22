namespace ORProof.Secondary
open StackMachine

/-- Filling one demand and then the other saturates the smaller of the
    total demand and capacity, independent of rewards or concrete limits. -/
theorem fill (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let y := min b c
    let x := min a (c-y)
    0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ x+y = min c (a+b) := by
  intro y x
  omega

theorem sourceRatio : typedGoal := by
  intro a b c m
  simp only [Int.ofNat_eq_coe, Int.natCast_mul]
  let y := min (min (b : Int) 7) c
  let x := min (min (a : Int) 7) (c-y)
  let f : Frame := {proc := 0, pc := 0, locals := []}
  let s : State := {stack := [f], account := {calls := [1]}}
  have result : ∃ e t, step m s = some (e,t) ∧ t.stack = [] ∧ t.answer = some [[x],[y]] :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨e,t,edge,done,answer⟩ := result
  let r : Report := ⟨[e],[[x],[y]],t.account⟩
  have cert : Certified m r := ⟨s,t,rfl,.cons edge (.nil _),done,answer,rfl⟩
  obtain ⟨hx,xa,hy,yb,total⟩ := fill (min (a : Int) 7) (min (b : Int) 7) c
    (by omega) (by omega) (by omega)
  refine ⟨r,(StackMachine.exact m r).mpr cert,⟨x,y,rfl,?_,by omega,?_,?_⟩,
    fun other h => StackMachine.unique cert ((StackMachine.exact m other).mp h)⟩
  · omega
  · rintro u v ⟨⟨u0,u7⟩,⟨v0,v7⟩,ua,vb,cap⟩
    omega
  · omega

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel
end ORProof.Secondary

run_cmd ORProof.audit `ORProof.Secondary.fill
run_cmd ORProof.audit `ORProof.Secondary.sourceRatio
run_cmd ORProof.audit `ORProof.Secondary.translation
run_cmd ORProof.audit `ORProof.Secondary.checked
