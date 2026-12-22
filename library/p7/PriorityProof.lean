namespace ORProof.Priority
open StackMachine

/-- Filling the preferred demand first simultaneously maximizes both
    prefix sums. No bound on the common resource or individual caps. -/
theorem prefixes (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let x := min a c
    let y := min b (c-x)
    0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ x+y ≤ c ∧
    ∀ u v : Int, 0 ≤ u → u ≤ a → 0 ≤ v → v ≤ b → u+v ≤ c →
      u ≤ x ∧ u+v ≤ x+y := by
  intro x y
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro u v u0 ua v0 vb uv
  omega

def machine (a b capacity : Nat) : Program :=
  ⟨[[a],[b],[capacity]],submitted.procs⟩

/-- The main instruction evaluates both expressions in the initial state. -/
theorem served (a b capacity : Nat) :
    let x := min (min (a : Int) 7) capacity
    let y := min (min (b : Int) 7) (capacity-x)
    ∃ r : Report, check (machine a b capacity) r = true ∧
      r.answer = [[x],[y]] ∧ r.events.length = 1 := by
  intro x y
  let p := machine a b capacity
  let f : Frame := {proc := 0, pc := 0, locals := []}
  let s : State := {stack := [f], account := {calls := [1]}}
  have h : ∃ e t, step p s = some (e,t) ∧ t.stack = [] ∧ t.answer = some [[x],[y]] := by
    exact ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨e,t,edge,done,answer⟩ := h
  let r : Report := ⟨[e],[[x],[y]],t.account⟩
  have cert : Certified p r := ⟨s,t,rfl,.cons edge (.nil _),done,answer,rfl⟩
  exact ⟨r,(StackMachine.exact p r).mpr cert,rfl,rfl⟩

theorem contract (a b capacity : Nat) :
    let machine : Program := ⟨[[a],[b],[capacity]],submitted.procs⟩
    ∃ r : Report, check machine r = true ∧
      (∃ x y : Int, r.answer = [[x],[y]] ∧
        0 ≤ x ∧ x ≤ 7 ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ 7 ∧ y ≤ b ∧ x+y ≤ capacity ∧
        (∀ u v : Int, 0 ≤ u → u ≤ 7 → u ≤ a → 0 ≤ v → v ≤ 7 → v ≤ b → u+v ≤ capacity →
          2*u+v ≤ 2*x+y)) ∧
      r.events.length = 1 ∧
      ∀ s : Report, check machine s = true → r = s := by
  intro p
  obtain ⟨r,ok,answer,len⟩ := served a b capacity
  refine ⟨r,ok,?_,len,fun s h => StackMachine.unique ((StackMachine.exact p r).mp ok)
    ((StackMachine.exact p s).mp h)⟩
  obtain ⟨x0,xa,y0,yb,cap,dom⟩ := prefixes (min a 7 : Int) (min b 7 : Int) capacity
    (by omega) (by omega) (by omega)
  refine ⟨_,_,answer,x0,by omega,by omega,y0,by omega,by omega,cap,?_⟩
  intro u v u0 u7 ua v0 v7 vb uv
  obtain ⟨left,both⟩ := dom u v u0 (by omega) v0 (by omega) uv
  omega

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel

end ORProof.Priority

run_cmd ORProof.audit `ORProof.Priority.prefixes
run_cmd ORProof.audit `ORProof.Priority.served
run_cmd ORProof.audit `ORProof.Priority.contract
run_cmd ORProof.audit `ORProof.Priority.translation
run_cmd ORProof.audit `ORProof.Priority.checked
