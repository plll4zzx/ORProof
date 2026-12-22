namespace ORProof.Auto
open StackMachine Segment FamilySource

def mainProc := submitted.procs[0]'(by decide)
def model (n : Nat) (rate : Nat → Int) : Program :=
  ⟨[[↑n],List.ofFn (fun j : Fin n => rate j.val)],submitted.procs⟩

def period (n : Nat) (rate : Nat → Int) (i : Nat) : Frame :=
  {proc := 0, pc := 2, locals := [some [↑i],some [sumI i rate]],
   loops := match i with
    | 0 => []
    | j+1 => [(2,(n : Int) - ↑j)]}

theorem sourceOptimal : typedGoal := by
  unfold typedGoal
  intro n rate
  apply complete
  · rfl
  apply advance
  · rfl
  apply advance
  · rfl
  refine counted n (period n rate) (proc := mainProc) (bl := mainProc.blocks[2]'(by decide))
    (fun _ _ => ⟨rfl,rfl⟩) (by rfl) ?_ ?_ ?_ ?_ ?_ ?_ _ rfl ⟨show 3 < 6 by decide,rfl⟩
  · intro i hi t ht
    simp only [List.mem_singleton] at ht
    subst t
    stack_arith
  · intro i hi
    stack_arith
  · intro i hi
    stack_arith
  · intro i hi old h
    cases i <;> simp [period] at h
    omega
  · intro i hi
    let f := setRank (period n rate i) (↑n - ↑i) true (mainProc.blocks[2]'(by decide))
    have item : Yields (model n rate) f (.index (.input 1) (.load (.slot 0))) (rate i) := by
      apply Segment.observed (j := i) (v := List.ofFn (fun j : Fin n => rate j.val)) (localRead rfl) rfl
      simp [hi]
    have add := assign (p := model n rate) (f := f) (proc := mainProc)
      (bl := mainProc.blocks[3]'(by decide)) (j := 1) ⟨rfl,rfl⟩ rfl
      (binaryOp (localRead (s := 1) (x := sumI i rate) rfl) item .add)
      (old := sumI i rate) rfl
    let g : Frame := {f with pc := 4, locals := [some [↑i],some [sumI (i+1) rate]]}
    have inc := assign (p := model n rate) (f := g) (proc := mainProc)
      (bl := mainProc.blocks[4]'(by decide)) (j := 0) ⟨rfl,rfl⟩ rfl
      (binaryOp (localRead (s := 0) (x := ↑i) rfl) (literal 1) .add) (old := ↑i) rfl
    have step := add.thenDo inc
    refine ⟨[(0,3),(0,4)],?_⟩
    cases i <;> exact step
  · let f := setRank (period n rate n) 0 false (mainProc.blocks[2]'(by decide))
    have last := branch (p := model n rate) (f := f) (proc := mainProc)
      (bl := mainProc.blocks[5]'(by decide)) ⟨rfl,rfl⟩ rfl
      (binaryOp (localRead (s := 1) (x := sumI n rate) rfl) (literal 0) .lt)
    apply via last
    by_cases cheap : sumI n rate < 0
    · simp only [binary,bit,decide_eq_true cheap,ite_true]
      refine returning (proc := mainProc) (bl := mainProc.blocks[6]'(by decide))
        (ys := [[1]]) ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl⟩) ?_
      intro r h
      refine ⟨1,h,by decide,?_⟩
      intro y hy
      change 1 * sumI n rate ≤ y * sumI n rate
      rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl <;> simp <;> omega
    · simp only [binary,bit,decide_eq_false cheap,Bool.false_eq_true,ite_false]
      refine returning (proc := mainProc) (bl := mainProc.blocks[7]'(by decide))
        (ys := [[0]]) ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl⟩) ?_
      intro r h
      refine ⟨0,h,by decide,?_⟩
      intro y hy
      change 0 * sumI n rate ≤ y * sumI n rate
      rcases (show y = 0 ∨ y = 1 by omega) with rfl|rfl <;> simp <;> omega

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel
end ORProof.Auto

run_cmd ORProof.audit `ORProof.Auto.sourceOptimal
run_cmd ORProof.audit `ORProof.Auto.translation
run_cmd ORProof.audit `ORProof.Auto.checked
