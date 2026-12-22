namespace ORProof.CoverStack
open StackMachine Segment Indexed AllActions Meter
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable (g : Matching.Graph) (score : Term)

def headCost : Counts := ⟨1,5+2*g.n+4*g.m,0,2+(g.m-1),0⟩

private theorem reduceWork {α : Type} (fn : Work → α × Work) (w : Work) :
    (modifyGet fn : Eval α) w = some (fn w) := rfl

theorem paidHead (s : Vec) (a : Nat) (h : List (Nat × Int))
    (old : h = [] ∨ ∃ r, h = [(2,r)] ∧ rank g s < r) (le : Matching.count g s ≤ g.n) :
    Effect (program g uncovered score) (frame g s a 2 h)
      (if 0 < maxWithZeroDefault (missing g s) g.m then point g s a else frame g s a 5 [])
      (code uncovered score) headBlock (headCost g) := by
  let p := program g uncovered score
  let f := frame g s a 2 h
  have n : Yields p f vertices (↑g.n) := inputRead rfl
  have m : Yields p f edges (↑g.m) := inputRead rfl
  have cn : Measured (value p f vertices) (↑g.n) ⟨1,0⟩ := fun _ => ⟨_,rfl,rfl,rfl⟩
  have cm : Measured (value p f edges) (↑g.m) ⟨1,0⟩ := fun _ => ⟨_,rfl,rfl,rfl⟩
  have count : Yields p f totalTerm (↑(Matching.count g s)) := by
    apply total n
    intro i hi w
    simp [evalTerm,readCell,modifyCounts,modify,requireSome,f,frame,cells,hi,guard,bind,
      StateT.bind,pure,StateT.pure,Option.bind,reduceWork,Keeps]
  have fee : Rated (value p f totalTerm) ⟨1+g.n*1,0+g.n*0⟩ := by
    apply ratedSum (r := ⟨1,0⟩) cn
    intro i hi
    refine ⟨↑(s i),?_⟩
    intro w
    simp [evalTerm,readCell,modifyCounts,modify,requireSome,f,frame,cells,hi,guard,bind,
      StateT.bind,pure,StateT.pure,Option.bind,reduceWork]
  have gaps : Rated (value p f (.maximum edges gap (.num 0))) ⟨1+g.m*4,0+(g.m-1)+g.m*0⟩ := by
    apply ratedPeak (r := ⟨4,0⟩) cm
    intro i hi
    have hr := g.valid i hi
    have hl := Nat.lt_trans (g.distinct i hi) hr
    refine ⟨missing g s i,?_⟩
    intro w
    simp [gap,used,endAt,evalTerm,readCell,modifyCounts,modify,changeEvent,requireSome,
      p,program,inputs,f,frame,cells,hi,hl,hr,binary,guard,bind,StateT.bind,pure,StateT.pure,
      Option.bind,reduceWork,missing]
  have valid : Yields p f (.bin .le totalTerm vertices) 1 := by
    simpa [binary,bit,le] using binaryOp count n .le
  have pass := signedPeak m (readGap g uncovered score s a h)
  have ih := chargedValue valid (ratedBin (by simp) fee ⟨_,cn⟩)
  have rh := chargedValue (binaryOp n count .sub) (ratedBin (by simp) ⟨_,cn⟩ fee)
  have th := chargedValue (binaryOp (literal 0) pass .lt) (ratedBin (by simp) (ratedNum _) gaps)
  have paid := Meter.loop (proc := code uncovered score) (bl := headBlock)
    (take := decide (0 < maxWithZeroDefault (missing g s) g.m)) rfl ih rh th
    (by change 0 ≤ rank g s; unfold rank; omega)
    (by rcases old with e|⟨r,e,lt⟩ <;> simp [f,frame,e, *]; exact lt)
  have clear : h.filter (fun x => x.1 != 2) = [] := by
    rcases old with e | ⟨r,e,_⟩ <;> simp [e]
  simp only [loopCost,combine] at paid
  have eq : (1+g.n*1+1)+(1+(1+g.n*1))+(0+(1+g.m*4)) = 5+2*g.n+4*g.m := by omega
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at paid eq
  rw [eq,← Nat.add_assoc 1 1] at paid
  split <;> rename_i active <;>
    simp only [setRank,f,frame,active,decide_true,decide_false,clear] at paid ⊢ <;> exact paid

def allocated : Frame :=
  {proc := 0,pc := 1,locals := [some (List.replicate g.n 0),none],sizes := [(0,g.n)]}

theorem paidInit : Effect (program g uncovered score) blank (allocated g)
    (code uncovered score) ⟨.init 0 true (some vertices) (.num 0),1,0⟩ ⟨1,1,g.n,0,0⟩ := by
  intro s
  refine ⟨_,_,rfl,?_,rfl,rfl,?_⟩
  · simp [back,blank,allocated]
  · simp [startWork]

theorem paidSeed : Effect (program g uncovered score) (allocated g) (frame g (fun _ => 0) 0 2 [])
    (code uncovered score) ⟨.init 1 false none (.num 0),2,0⟩ ⟨1,0,1,0,0⟩ := by
  have empty : cells g.n (fun _ => 0) = List.replicate g.n 0 := by
    apply List.ext_getElem <;> simp [cells]
  simp only [frame, empty]
  exact fun _ => ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

theorem paidWrite (s : Vec) (i : Nat) (h : List (Nat × Int)) (hi : i < g.m) :
    Effect (program g uncovered score) (frame g s i 4 h) (frame g (Matching.add g s i) i 2 h)
      (code uncovered score) writeBlock ⟨1,4,2,0,2⟩ := by
  intro st
  have hr := g.valid i hi
  have hl := Nat.lt_trans (g.distinct i hi) hr
  have readL : (program g uncovered score).inputs[2]? = some (cells g.m g.left) := rfl
  have readR : (program g uncovered score).inputs[3]? = some (cells g.m g.right) := rfl
  have l : (cells g.m g.left)[i]? = some (↑(g.left i)) := by simp [cells,hi]
  have r : (cells g.m g.right)[i]? = some (↑(g.right i)) := by simp [cells,hi]
  have roomL : g.left i < (cells g.n s).length := by simpa [cells] using hl
  have roomR : g.right i < (cells g.n s).length := by simpa [cells] using hr
  simp only [frame,Matching.add,← cellsPut g _ _ hr,← cellsPut g _ _ hl]
  simp [perform,writeBlock,endAt,edge,StackMachine.prepare,commit,StackMachine.put,
    List.mapM_cons,List.foldlM_cons,value,evalTerm,readCell,modifyCounts,changeEvent,modify,
    guard,bind,StateT.bind,pure,StateT.pure,Option.bind,requireSome,Option.mapM,reduceWork,
    readL,readR,l,r,roomL,roomR,back,startWork,Nat.ne_of_lt (g.distinct i hi)]
  exact ⟨_,_,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

end ORProof.CoverStack
run_cmd ORProof.audit `ORProof.CoverStack.paidHead
run_cmd ORProof.audit `ORProof.CoverStack.paidInit
run_cmd ORProof.audit `ORProof.CoverStack.paidSeed
run_cmd ORProof.audit `ORProof.CoverStack.paidWrite
