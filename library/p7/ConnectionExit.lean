namespace ORProof.Connection
open StackMachine Segment GridSearch PairChoice Sweep
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

variable {d : Data} {u : Pick} {xs : Cell} {q col tmp : Slot} {f : Frame}

def out (d : Data) (xs : Cell) (q : Slot) (u : Pick) (col tmp : Slot)
    (x y : Cell) (pc : Nat) : Frame :=
  {proc := 0, pc, sizes := [(10,d.m),(9,d.n),(0,d.n*d.m)]
   locals := [some xs,scalar d.n,q,some [u.gain],scalar u.row,scalar u.col,
     scalar d.n,col,tmp,some x,some y]}

def zeros (d : Data) (xs : Cell) (q : Slot) (u : Pick) (col tmp : Slot) (pc : Nat) : Frame :=
  out d xs q u col tmp (List.replicate d.n 0) (List.replicate d.m 0) pc

/-- Both output positions use the pre-state. The trace must report both
    writes in program order and account for both indexed stores. -/
theorem setPair (hi : u.row < d.n) (hj : u.col < d.m) :
    Path (model d) (zeros d xs q u col tmp 26)
      (out d xs q u col tmp ((List.replicate d.n 0).set u.row 1)
        ((List.replicate d.m 0).set u.col 1) 27) [(0,26)] := by
  apply single (proc := proc) (bl := block 26) ⟨rfl,rfl⟩
  intro s rest
  let w := startWork (zeros d xs q u col tmp 26) rest
  refine ⟨{w with event := {w.event with writes := [(9,some u.row,1),(10,some u.col,1)]}
                  counts := {steps := 1,reads := 2,writes := 2,indexed := 2}},?_,rfl,rfl⟩
  have instr : (block 26).instr =
      .update [⟨9,some (slot 4),.num 1⟩,⟨10,some (slot 5),.num 1⟩] := rfl
  have modifyWork (fn : Work → Work) (a : Work) : (modify fn : Eval Unit) a = some ((),fn a) := rfl
  have pureWork {α : Type} (x : α) (a : Work) : (pure x : Eval α) a = some (x,a) := rfl
  simp [perform,instr,List.mapM_cons,prepare,Option.mapM,bind,StateT.bind,Option.bind,
    commit,requireSome,put,guard,pureWork,zeros,out,scalar,slot,StackMachine.value,evalTerm,
    modifyCounts,readCell,modifyWork,changeEvent,hi,hj]
  repeat' first | rfl | apply And.intro

theorem result {x y : Cell} {post : List Cell → Prop} (h : post [x,y]) :
    Terminal (model d) post (out d xs q u col tmp x y 27) :=
  ⟨proc,block 27,[x,y],⟨rfl,rfl⟩,h,fun _ => ⟨_,rfl⟩⟩

theorem recover (d : Data) : Part (model d) (winner d) (Terminal (model d) (Outcome d)) 3 4 := by
  intro f win
  obtain ⟨xs,q,u,col,tmp,best,rfl⟩ := win
  let f := scanFrame d xs q d.n col u tmp 23 []
  have x := fill (f := f) (p := model d) (proc := proc) (bl := block 23) (j := 9) (n := d.n)
    ⟨rfl,rfl⟩ rfl (inputRead (s := 1) rfl) (literal 0) (show 9 < 11 by decide)
  have y := fill (f := filled f 24 9 d.n 0) (p := model d) (proc := proc) (bl := block 24)
    (j := 10) (n := d.m) ⟨rfl,rfl⟩ rfl (inputRead (s := 0) rfl) (literal 0) (show 10 < 11 by decide)
  have test := branch (f := zeros d xs q u col tmp 25) (p := model d) (proc := proc)
    (bl := block 25) (x := bit (0 < u.gain)) ⟨rfl,rfl⟩ rfl
    (binaryOp (literal 0) (localRead (s := 3) (x := u.gain) rfl) .lt)
  apply later (lo := 0) (hi := 1) ((x.thenDo y).thenDo test)
  by_cases pos : 0 < u.gain
  · simp only [decide_eq_true pos]
    obtain ⟨hi,hj,_⟩ := best.2.1 pos
    exact widen (move (setPair (d := d) (u := u) hi hj) (result (accept best pos))) (by simp) (by simp)
  · simp only [decide_eq_false pos]
    exact widen (stay (result (decline best (by omega)))) (by decide) (by decide)

theorem beginScan (d : Data) : Part (model d) (ready d) (winner d)
    (passEvents d 3 + 4) (passEvents d 7 + 4) := by
  rintro _ ⟨xs,q,ht,rfl⟩
  let f := writeFrame d d.n q xs 9 []
  have gain := Segment.temp (f := f) (p := model d) (proc := proc) (bl := block 9)
    (j := 3) ⟨rfl,rfl⟩ rfl (binaryOp (literal 0) (literal 0) .sub) (show 3 < 11 by decide)
  apply later gain
  refine later (zero (proc := proc) (bl := block 10) (j := 4) ⟨rfl,rfl⟩ rfl (by change 4 < 11; decide)) ?_
  refine later (zero (proc := proc) (bl := block 11) (j := 5) ⟨rfl,rfl⟩ rfl (by change 5 < 11; decide)) ?_
  refine later (zero (proc := proc) (bl := block 12) (j := 6) ⟨rfl,rfl⟩ rfl (by change 6 < 11; decide)) ?_
  apply scan ht q
  exact ⟨⟨0,0,0⟩,none,none,by rw [Nat.zero_mul]; exact initial _,rfl⟩

def initFrame : Frame := {proc := 0,pc := 0,locals := List.replicate 11 none}

theorem startup (d : Data) : To (model d) initFrame (winner d)
    (passEvents d 3 + (passEvents d 3 + 4) + 2)
    (passEvents d 4 + (passEvents d 7 + 4) + 2) := by
  have len : Yields (model d) initFrame (.bin .mul (sizeTerm 1) (sizeTerm 0)) ↑(d.n*d.m) := by
    simpa only [sizeTerm,binary,Int.natCast_mul] using
      binaryOp (inputRead (p := model d) (f := initFrame) (s := 1) (x := ↑d.n) rfl)
        (inputRead (s := 0) (x := ↑d.m) rfl) .mul
  have table := fill (proc := proc) (bl := block 0) (j := 0) ⟨rfl,rfl⟩ rfl len (literal 0)
    (show 0 < 11 by decide)
  apply later table
  refine later (zero (proc := proc) (bl := block 1) (j := 1) ⟨rfl,rfl⟩ rfl (by change 1 < 11; decide)) ?_
  apply join (buildTable d) (beginScan d)
  exact ⟨_,none,by rw [Nat.zero_mul]; exact blank (by decide),rfl⟩

theorem sourceOptimal : typedGoal := by
  unfold typedGoal
  intro m n cost left right limit
  let d : Data := ⟨m,n,cost,left,right,limit⟩
  apply Auto.complete
  · rfl
  refine Sweep.run (chain (startup d) (recover d)) ?_ _ rfl ⟨show 3 < 6 by decide,rfl⟩
  rintro _ ⟨pr,bl,ys,pc,h,eff⟩
  apply Auto.returning pc eff
  intro r hr
  rw [hr]
  exact h

theorem contract :
  ∀ (m n : Nat) (finish : Nat → Nat) (inbound outbound : Nat → Int) (depart : Nat → Nat),
    let input : List Cell :=
      [[↑m],[↑n],List.ofFn (fun i : Fin n => ↑(finish i.val)),
       List.ofFn (fun i : Fin n => inbound i.val),List.ofFn (fun j : Fin m => outbound j.val),
       List.ofFn (fun j : Fin m => ↑(depart j.val))]
    let machine : Program := ⟨input,submitted.procs⟩
    ∃ r : Report, check machine r = true ∧
      n*(8 + m*6) + 12 ≤ r.events.length ∧ r.events.length ≤ n*(8 + m*11) + 13 ∧
      ∀ s : Report, check machine s = true → r = s := by
  intro m n cost left right limit
  let d : Data := ⟨m,n,cost,left,right,limit⟩
  obtain ⟨r,checkOK,_,lb,ub,unique⟩ :=
    Sweep.events rfl rfl ⟨show 3 < 6 by decide,rfl⟩ (chain (startup d) (recover d))
  refine ⟨r,checkOK,?_,?_,unique⟩
  · simp only [passEvents,d,Nat.mul_add,← Nat.mul_assoc] at lb ⊢
    omega
  · simp only [passEvents,d,Nat.mul_add,← Nat.mul_assoc] at ub ⊢
    omega

theorem translation : submitted = encoded := rfl
theorem checked : check submitted observed = true := by decide +kernel

end ORProof.Connection

run_cmd ORProof.audit `ORProof.Connection.setPair
run_cmd ORProof.audit `ORProof.Connection.result
run_cmd ORProof.audit `ORProof.Connection.recover
run_cmd ORProof.audit `ORProof.Connection.beginScan
run_cmd ORProof.audit `ORProof.Connection.startup
run_cmd ORProof.audit `ORProof.Connection.sourceOptimal
run_cmd ORProof.audit `ORProof.Connection.contract
run_cmd ORProof.audit `ORProof.Connection.translation
run_cmd ORProof.audit `ORProof.Connection.checked
