namespace ORProof.ScheduleStack
open StackMachine Segment Indexed

def cells (n : Nat) (v : Vec) : Cell := List.ofFn fun i : Fin n => (v i.val : Int)

theorem cellsSet (v : Vec) (x : Nat) {n i : Nat} (lt : i < n) :
    (cells n v).set i (↑x) = cells n (Indexed.put v i x) := by
  apply List.ext_getElem
  · simp [cells]
  intro k h h'
  by_cases e : i = k
  · subst i; simp [cells,Indexed.put,lt]
  · simp [cells,List.getElem_set,e,Indexed.put,Ne.symm e]

/-- The two temporary slots are uninitialized on the first visit. -/
structure Scratch where
  machine : Nat := 0
  job : Option Cell := none
  best : Option Cell := none
  ranks : List (Nat × Int) := []

def stage (n : Nat) (v : Vec) (j : Nat) (s : Allocation.State) (q : Scratch) (pc : Nat) : Frame :=
  {proc := 0, pc, sizes := [(1,2),(0,n)], loops := q.ranks
   locals := [some (cells n s.plan),some [↑(s.load 0),↑(s.load 1)],some [↑s.i],some [↑q.machine],
     some [↑(Allocation.base n v)],some [↑j],some [↑n],q.job,q.best]}

def Ready (n : Nat) (v : Vec) (j : Nat) (s : Allocation.State) (u : Frame) : Prop :=
  ∃ q, u = stage n v j s q 13 ∧ (q.ranks = [] ∨ ∃ r, q.ranks = [(13,r)] ∧ (n : Int) - s.i < r)

variable {n j : Nat} {v : Vec} {s : Allocation.State} {q : Scratch}

theorem fresh : Ready n v j Allocation.initial (place n v j) := by
  have zero : cells n Allocation.initial.plan = List.replicate n 0 := by
    apply List.ext_getElem <;> simp [cells,Allocation.initial]
  refine ⟨{},?_,.inl rfl⟩
  unfold stage
  rw [zero]
  rfl

def enteredLoop (n : Nat) (s : Allocation.State) (q : Scratch) :=
  {q with ranks := [(13,(n : Int) - s.i)]}

theorem guardPath (q : Scratch) (h : q.ranks = [] ∨ ∃ r, q.ranks = [(13,r)] ∧ (n : Int) - s.i < r)
    (le : s.i ≤ n) :
    Path (program n v) (stage n v j s q 13)
      (if s.i < n then stage n v j s (enteredLoop n s q) 14
       else stage n v j s {q with ranks := []} 22) [(0,13)] := by
  have drop : ∀ r, q.ranks.lookup 13 = some r → (n : Int) - s.i < r := by
    rcases h with eq | ⟨old,eq,lt⟩ <;> simp [eq, *]
  have move : Path (program n v) (stage n v j s q 13)
      (setRank (stage n v j s q 13) (↑n - ↑s.i) (decide (s.i < n)) (code.blocks[13]'(by decide)))
      [(0,13)] := by
    refine loopTest (proc := code) ⟨rfl,rfl⟩ (by rfl) ?_ ?_ ?_ (by omega) drop
    · intro term ht
      simp only [List.mem_singleton] at ht
      subst term
      rw [show (1 : Int) = binary .le s.i n by simp [binary,bit,le]]
      exact binaryOp (localRead rfl) (inputRead rfl) .le
    · exact binaryOp (inputRead rfl) (localRead rfl) .sub
    · rw [show bit (s.i < n) = binary .lt s.i n by simp [binary,bit]]
      exact binaryOp (localRead rfl) (inputRead rfl) .lt
  have clear : q.ranks.filter (fun x => x.1 != 13) = [] := by
    rcases h with eq | ⟨r,eq,_⟩ <;> simp [eq]
  split <;> rename_i hlt <;>
    simp only [setRank,stage,enteredLoop,hlt,decide_true,decide_false,clear] at move ⊢ <;> exact move

def jobAt (q : Scratch) (k : Nat) := {q with job := some [↑k]}

theorem reorder (n : Nat) (v : Vec) (j : Nat) (s : Allocation.State) (q : Scratch) :
    ∃ sites, Path (program n v) (stage n v j s q 14)
      (stage n v j s (jobAt q (front j s.i)) 19) sites := by
  let p := program n v
  let f := stage n v j s
  let u := jobAt q s.i
  have init := temp (p := p) (f := f q 14) (proc := code) (bl := code.blocks[14]'(by decide))
    (j := 7) ⟨rfl,rfl⟩ rfl (binaryOp (localRead (s := 2) (x := ↑s.i) rfl) (literal 0) .sub)
    (show 7 < 9 by decide)
  rw [show binary .sub (↑s.i) 0 = ↑s.i by simp [binary]] at init
  have first := branch (p := p) (f := f u 15) (proc := code) (bl := code.blocks[15]'(by decide))
    ⟨rfl,rfl⟩ rfl (binaryOp (localRead (s := 2) (x := ↑s.i) rfl) (literal 0) .eq)
  by_cases start : s.i = 0
  · rw [show binary .eq (↑s.i) 0 = 1 by simp [start,binary,bit]] at first
    have copy : Path p (f u 16) (f (jobAt q j) 19) [(0,16)] := by
      apply single (proc := code) (bl := code.blocks[16]'(by decide)) ⟨rfl,rfl⟩
      intro st rest
      exact ⟨_,rfl,rfl,rfl⟩
    rw [show front j s.i = j by simp [front,start]]
    exact ⟨_,(init.thenDo first).thenDo copy⟩
  rw [show binary .eq (↑s.i) 0 = 0 by simp [binary,bit]; omega] at first
  have cmp := branch (p := p) (f := f u 17) (proc := code) (bl := code.blocks[17]'(by decide))
    ⟨rfl,rfl⟩ rfl (binaryOp (localRead (s := 2) (x := ↑s.i) rfl)
      (localRead (s := 5) (x := ↑j) rfl) .le)
  by_cases shift : s.i ≤ j
  · rw [show binary .le (↑s.i) j = 1 by simp [shift,binary,bit]] at cmp
    have dec := assign (p := p) (f := f u 18) (proc := code) (bl := code.blocks[18]'(by decide))
      (j := 7) ⟨rfl,rfl⟩ rfl (binaryOp (localRead (s := 2) (x := ↑s.i) rfl) (literal 1) .sub)
      (old := ↑s.i) rfl
    rw [show binary .sub (↑s.i) 1 = ↑(front j s.i) by simp [front,binary,start,shift]; omega] at dec
    exact ⟨_,((init.thenDo first).thenDo cmp).thenDo dec⟩
  rw [show binary .le (↑s.i) j = 0 by simp [shift,binary,bit]] at cmp
  rw [show front j s.i = s.i by simp [front,start,shift]]
  exact ⟨_,(init.thenDo first).thenDo cmp⟩

def localTerm (i : Nat) := Term.load (.slot i)
def helper : Proc :=
  ⟨1,2,[(0,true),(1,true)],
    [.bin .both (.bin .le (.num 0) (localTerm 0)) (.bin .le (.num 0) (localTerm 1))],
    [.bin .both (.bin .le .result (localTerm 0)) (.bin .le .result (localTerm 1)),
     .bin .either (.bin .eq .result (localTerm 0)) (.bin .eq .result (localTerm 1))],
    true,none,0,[⟨.branch (.bin .le (localTerm 0) (localTerm 1)),1,2⟩,
      ⟨.ret (localTerm 0),0,0⟩,⟨.ret (localTerm 1),0,0⟩]⟩

def child (a b pc : Nat) : Frame :=
  {proc := 1, pc, target := 8, locals := [some [↑a],some [↑b]]}

def resultAt (q : Scratch) (s : Allocation.State) :=
  {q with best := some [↑(Allocation.least (s.load 0) (s.load 1))]}

private theorem updateWork {α : Type} (m : Work → α × Work) (w : Work) :
    (modifyGet m : Eval α) w = some (m w) := rfl

theorem push (a b : Nat) (w : Work) :
    ∃ u, enter (program n v) 1 8 [↑a,↑b] w = some (child a b 0,u) ∧ Keeps w u := by
  have lookup : (program n v).procs[1]? = some helper := rfl
  simp [enter,lookup,helper,requireSome,validate,List.forM,ForIn.forIn,StackMachine.put,
    value,evalTerm,readCell,localTerm,modifyCounts,modify,Option.mapM,guard,child,
    bind,StateT.bind,pure,StateT.pure,Option.bind,binary,bit,updateWork]
  all_goals first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨_,⟨rfl,rfl⟩,rfl,rfl⟩

theorem pop (a b : Nat) (caller : Frame) (room : 8 < caller.locals.length)
    (st : State) (rest : List Frame) (w : Work) :
    let pc := if a ≤ b then 1 else 2
    ∃ u, perform (program n v) st (child a b pc) (caller :: rest) helper
       (helper.blocks[pc]'(by dsimp [pc]; split <;> decide)) w =
       some (back st {caller with locals := caller.locals.set 8 (some [↑(Allocation.least a b)])} rest,u)
       ∧ Keeps w u := by
  dsimp only
  by_cases le : a ≤ b
  case' neg =>
    have lt : ¬a < b := by omega
    have diff : b ≠ a := by omega
    have ne : (b:Int) ≠ ↑a := by omega
  all_goals
    simp [perform,helper,child,requireSome,validate,List.forM,ForIn.forIn,StackMachine.put,
      value,evalTerm,readCell,localTerm,modifyCounts,changeEvent,modify,guard,room,
      bind,StateT.bind,pure,StateT.pure,Option.bind,binary,bit,updateWork,Allocation.least,le, Keeps, *]

theorem callLeast (n : Nat) (v : Vec) (j : Nat) (s : Allocation.State) (q : Scratch) :
    let pc := if s.load 0 ≤ s.load 1 then 1 else 2
    Path (program n v) (stage n v j s q 19) (stage n v j s (resultAt q s) 20)
      [(0,19),(1,0),(1,pc)] := by
  intro pc st rest stack valid
  let p := program n v
  let f := stage n v j s q 19
  let next := stage n v j s q 20
  let a := s.load 0
  let b := s.load 1
  have helperAt : p.procs[1]? = some helper := rfl
  have room := (List.getElem?_eq_some_iff.mp helperAt).choose
  change 1 < (program n v).procs.length at room
  rw [valid.2] at room
  let count := st.account.calls.get ⟨1,room⟩
  have countEq : st.account.calls[1]? = some count := by simp [count,room]
  let pushed : State := {st with
    account := {st.account with calls := st.account.calls.set 1 (count+1)}
    stack := child a b 0 :: next :: rest}
  have ok : Valid p pushed := ⟨valid.1,by simp [pushed,p,valid.2]⟩
  let args := [Term.index (.slot 1) (.num 0),Term.index (.slot 1) (.num 1)]
  have getArgs : ∃ w, args.mapM (value p f) (startWork f rest) =
      some ([↑a,↑b],w) ∧ Keeps (startWork f rest) w := ⟨_,rfl,rfl,rfl⟩
  obtain ⟨w,argEq,kw⟩ := getArgs
  obtain ⟨z,eq,kz⟩ := push (n := n) (v := v) a b w
  let invoke : Block := ⟨.call 8 1 args false,20,0⟩
  have effect : perform p st f rest code invoke (startWork f rest) = some (pushed,z) := by
    have level : helper.level < code.level := by decide
    simp only [perform,invoke,bind,StateT.bind,argEq,Option.bind]
    change enter p 1 8 [↑a,↑b] w = some (child a b 0,z) at eq
    simp [eq,requireSome,helperAt,level,guard,countEq,pure,StateT.pure,bind,StateT.bind]
    rfl
  have callPC : At p f code invoke := ⟨rfl,rfl⟩
  obtain ⟨t,first,mid,vt⟩ := transition callPC stack ok effect
  have cmp := branch (p := p) (f := child a b 0) (proc := helper)
    (bl := helper.blocks[0]'(by decide)) ⟨rfl,rfl⟩ rfl
    (binaryOp (localRead (s := 0) (x := ↑a) rfl) (localRead (s := 1) (x := ↑b) rfl) .le)
  have test : (if binary .le (↑a) b != 0 then 1 else 2) = pc := by
    change _ = if a ≤ b then 1 else 2
    by_cases h : a ≤ b <;> simp [binary,bit,h]
  change Path p (child a b 0) (child a b (if binary .le (↑a) b != 0 then 1 else 2)) [(1,0)] at cmp
  rw [test] at cmp
  obtain ⟨t',es,steps,atRet,vt',sites⟩ := cmp t (next::rest) mid vt
  obtain ⟨u,ret,ku⟩ := pop (n := n) (v := v) a b next (show 8 < 9 by decide)
    t' rest (startWork (child a b pc) (next::rest))
  have retPC : At p (child a b pc) helper (helper.blocks[pc]'(by unfold pc; split <;> decide)) :=
    ⟨helperAt,by change helper.blocks[pc]? = _; simp [show pc < helper.blocks.length by unfold pc; split <;> decide]⟩
  have again : Valid p (back t' (stage n v j s (resultAt q s) 20) rest) := vt'
  obtain ⟨last,edge,ls,lv⟩ := transition retPC (rest := next :: rest) atRet again ret
  refine ⟨last,z.event :: (es ++ [u.event]),.cons first
    (Segment.append steps (.cons edge (.nil _))),ls,lv,?_⟩
  have kept := kw.trans kz
  simp only [List.map_cons,List.map_append,sites,List.map_nil,kept.1,kept.2,ku.1,ku.2]
  rfl

open StackPaths

def eligible := Term.bin .eq (.index (.slot 1) (localTerm 3)) (localTerm 8)

theorem domain (n : Nat) (v : Vec) (j : Nat) (s : Allocation.State) (q : Scratch) :
    let f := stage n v j s (resultAt q s) 20
    ∃ m w best cost, menu (program n v) f 3 (.num 2) eligible (localTerm 3) (startWork f []) = some (m,w) ∧
       m.best = some (best,cost) ∧ (Allocation.pack n v j).allowed s best ∧
       (∀ a, a ∈ m.choices ↔ (Allocation.pack n v j).allowed s a) := by
  intro f
  have shape (w : Work) :
      ∃ u, menu (program n v) f 3 (.num 2) eligible (localTerm 3) w =
        some (if s.load 0 < s.load 1 then ⟨[0],some (0,0)⟩
              else if s.load 1 < s.load 0 then ⟨[1],some (1,1)⟩
              else ⟨[1,0],some (0,0)⟩,u) := by
    have range : List.range 2 = [0,1] := rfl
    rcases Nat.lt_trichotomy (s.load 0) (s.load 1) with h|h|h
    case' inl =>
      have le : s.load 0 ≤ s.load 1 := by omega
      have ne : (s.load 1 : Int) ≠ ↑(s.load 0) := by omega
    case' inr.inr =>
      have lt : ¬s.load 0 < s.load 1 := by omega
      have le : ¬s.load 0 ≤ s.load 1 := by omega
      have ne : (s.load 0 : Int) ≠ ↑(s.load 1) := by omega
    all_goals
      simp [menu,value,evalTerm,eligible,localTerm,readCell,modifyCounts,modify,
        bind,StateT.bind,requireSome,guard,pure,StateT.pure,Option.bind,updateWork,
        binary,bit,StackMachine.put,range,List.foldlM_cons,f,stage,resultAt,Allocation.least, *]
  obtain ⟨u,eq⟩ := shape (startWork f [])
  have law (a : Nat) : (Allocation.pack n v j).allowed s a ↔
      (a = 0 ∧ s.load 0 ≤ s.load 1) ∨ (a = 1 ∧ s.load 1 ≤ s.load 0) := by
    simp only [Allocation.pack,Allocation.least]
    by_cases ha : a < 2
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> split <;> omega
    · omega
  split at eq
  · refine ⟨_,u,0,0,eq,rfl,?_,?_⟩ <;> simp [law] <;> intros <;> omega
  split at eq
  · refine ⟨_,u,1,1,eq,rfl,?_,?_⟩ <;> simp [law] <;> intros <;> omega
  · refine ⟨_,u,0,0,eq,rfl,?_,?_⟩ <;> simp [law] <;> intros <;> omega

def changes : Block :=
  ⟨.update [⟨0,some (localTerm 7),localTerm 3⟩,
    ⟨1,some (localTerm 3),.bin .add (.index (.slot 1) (localTerm 3)) (.index (.input 1) (localTerm 7))⟩,
    ⟨2,none,.bin .add (localTerm 2) (.num 1)⟩],13,0⟩

theorem save (q : Scratch) {a : Nat} (ha : a < 2) (hj : front j s.i < n) :
    let scratch := {jobAt q (front j s.i) with machine := a}
    Path (program n v) (stage n v j s scratch 21)
      (stage n v j (Allocation.place v j s a) scratch 13) [(0,21)] := by
  intro scratch
  apply single (proc := code) (bl := changes) ⟨rfl,rfl⟩
  intro st rest
  have inputs : (program n v).inputs[1]? = some (cells n v) := rfl
  have read : (cells n v)[front j s.i]? = some (↑(v (front j s.i))) := by simp [cells,hj]
  have room : front j s.i < (cells n s.plan).length := by simpa [cells] using hj
  simp only [stage,Allocation.place,← cellsSet s.plan a hj]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    simp [perform,changes,localTerm,jobAt,stage,scratch,StackMachine.prepare,commit,StackMachine.put,
      List.mapM_cons,List.foldlM_cons,value,evalTerm,readCell,modifyCounts,changeEvent,modify,
      guard,bind,StateT.bind,pure,StateT.pure,Option.bind,requireSome,Option.mapM,updateWork,
      inputs,read,room,binary,Indexed.put,back,startWork]

def result (n : Nat) (v : Vec) (ys : List Cell) : Prop :=
  ∃ m, ys = [cells n m] ∧ Allocation.quality n v m

theorem takeStep (x : Allocation.State) (u : Frame) (h : Ready n v j x u)
    (safe : (Allocation.pack n v j).safe x) (live : (Allocation.pack n v j).guard x)
    (ih : ∀ a, (Allocation.pack n v j).allowed x a → ∀ g,
      Ready n v j ((Allocation.pack n v j).step x a) g →
      AllActions.From (program n v) g (result n v)) :
    AllActions.From (program n v) u (result n v) := by
  obtain ⟨q,rfl,rank⟩ := h
  change x.i < n at live
  have step := guardPath (j := j) (v := v) q rank safe.1
  rw [if_pos live] at step
  let active := enteredLoop n x q
  let job := jobAt active (front j x.i)
  obtain ⟨_,order⟩ := reorder n v j x active
  apply AllActions.via ((step.thenDo order).thenDo (callLeast n v j x job))
  refine AllActions.choose (proc := code) (bl := code.blocks[20]'(by decide))
    ((Allocation.pack n v j).allowed x) ⟨rfl,rfl⟩ (by rfl) (domain n v j x job) ?_
  intro a ha
  have write := save (s := x) (v := v) (resultAt active x) ha.1 (safe.2 live).1
  apply AllActions.via write
  apply ih a ha
  refine ⟨_,rfl,.inr ⟨_,rfl,?_⟩⟩
  change (n : Int) - ↑(x.i+1) < ↑n - ↑x.i
  omega

theorem leaveLoop (x : Allocation.State) (u : Frame) (h : Ready n v j x u)
    (safe : (Allocation.pack n v j).safe x) (exit : ¬(Allocation.pack n v j).guard x)
    (good : Allocation.quality n v ((Allocation.pack n v j).answer x)) :
    AllActions.From (program n v) u (result n v) := by
  obtain ⟨q,rfl,rank⟩ := h
  change ¬ x.i < n at exit
  have step := guardPath (j := j) (v := v) q rank safe.1
  rw [if_neg exit] at step
  apply AllActions.via step
  exact AllActions.finish (proc := code) (bl := code.blocks[22]'(by decide))
    (ys := [cells n x.plan]) ⟨rfl,rfl⟩ (fun _ => ⟨_,rfl⟩) ⟨x.plan,rfl,good⟩

theorem allocation (chosen : Allocation.selected n v j) :
    AllActions.From (program n v) (place n v j) (result n v) :=
  AllActions.simulateAll (Ready n v j) takeStep leaveLoop (Allocation.packSound chosen) fresh

theorem solves (n : Nat) (v : Vec) :
    AllActions.Total (program n v) initial (result n v) := by
  cases n with
  | zero =>
    obtain ⟨t,es,steps,last,ans⟩ := empty v
    exact AllActions.segment steps
      (AllActions.returned last ans ⟨Allocation.initial.plan,rfl,Allocation.empty v⟩)
  | succ k =>
    obtain ⟨s,t,es,j,init,steps,stack,ok,chosen⟩ := selectionFromStart (n := k+1) (v := v) (by omega)
    rw [beginRun] at init
    cases init
    exact AllActions.segment steps (allocation chosen t stack ok)

theorem guarantee (n : Nat) (v : Vec) :
    (∀ m, Allocation.binary n m → Allocation.base n v ≤ Allocation.cost n v m) ∧
    ∃ s, start (program n v) = some s ∧
      (∃ d, StackPaths.Closed (program n v) true d s) ∧
      (∃ r, StackPaths.Walk (program n v) true s r) ∧
      ∀ r, StackPaths.Walk (program n v) true s r →
        ∃ m, r.answer = [cells n m] ∧ Allocation.binary n m ∧
          3 * Allocation.cost n v m ≤ 4 * Allocation.base n v ∧
          (Allocation.base n v = 0 → Allocation.cost n v m = 0) := by
  have all := solves n v
  obtain ⟨r,path,_⟩ := AllActions.witness all
  exact ⟨fun _ h => Allocation.reference v h,initial,beginRun,all.1,⟨r,path⟩,all.2⟩

end ORProof.ScheduleStack

run_cmd ORProof.audit `ORProof.ScheduleStack.cellsSet
run_cmd ORProof.audit `ORProof.ScheduleStack.fresh
run_cmd ORProof.audit `ORProof.ScheduleStack.guardPath
run_cmd ORProof.audit `ORProof.ScheduleStack.reorder
run_cmd ORProof.audit `ORProof.ScheduleStack.push
run_cmd ORProof.audit `ORProof.ScheduleStack.pop
run_cmd ORProof.audit `ORProof.ScheduleStack.callLeast
run_cmd ORProof.audit `ORProof.ScheduleStack.domain
run_cmd ORProof.audit `ORProof.ScheduleStack.save
run_cmd ORProof.audit `ORProof.ScheduleStack.takeStep
run_cmd ORProof.audit `ORProof.ScheduleStack.leaveLoop
run_cmd ORProof.audit `ORProof.ScheduleStack.allocation
run_cmd ORProof.audit `ORProof.ScheduleStack.solves
run_cmd ORProof.audit `ORProof.ScheduleStack.guarantee
