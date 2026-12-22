/- Load after RollingStep. -/

namespace ORProof.RollingStep
open StackMachine Segment InPlace InPlace.Cells InPlace.Selection

def zeroVec : Block := ⟨.init 7 true (some count) (.num 0),15,0⟩
def roomInit : Block := ⟨.init 8 false none (.bin .sub cap (.num 0)),16,0⟩
def kInit : Block := ⟨.init 9 false none (.bin .sub count (.num 0)),17,0⟩
def limits : List Term :=
  [.bin .le (.num 0) (slot 9), .bin .le (slot 9) count,
   .bin .le (.num 0) (slot 8), .bin .le (slot 8) cap]
def revHead : Block := ⟨.loop (.bin .lt (.num 0) (slot 9)) limits (slot 9),18,22⟩
def prev : Block := ⟨.init 10 false none (.bin .sub (slot 9) (.num 1)),19,0⟩
def marker := Term.index (.slot 2) (.bin .add (.bin .mul (slot 10) (slot 0)) (slot 8))
def takeTest : Block := ⟨.branch (.bin .eq marker (.num 1)),20,21⟩
def subtract := Term.bin .sub (slot 8) (.index (.input 3) (slot 10))
def selectItem : Block := ⟨.update [⟨7,some (slot 10),.num 1⟩,⟨8,none,subtract⟩],21,0⟩
def move : Block := ⟨.update [⟨9,none,slot 10⟩],17,0⟩
def answer : Block := ⟨.finish [slot 7],0,0⟩

structure BackCode (ps : List Proc) (proc : Proc) : Prop where
  entry : ps[0]? = some proc
  vec : proc.blocks[14]? = some zeroVec
  room : proc.blocks[15]? = some roomInit
  index : proc.blocks[16]? = some kInit
  header : proc.blocks[17]? = some revHead
  prevPC : proc.blocks[18]? = some prev
  testPC : proc.blocks[19]? = some takeTest
  takePC : proc.blocks[20]? = some selectItem
  movePC : proc.blocks[21]? = some move
  finalPC : proc.blocks[22]? = some answer

def natCell (x : Nat) : Int := x
structure Back (e : Store) (n W k c : Nat) (b : Buffer Int Bool) (x : Indexed.Vec) : Prop where
  stride : e[0]? = some (some [((W+1 : Nat) : Int)])
  marks : Represents e 2 (n*(W+1)) bit b.mark
  chosen : Represents e 7 n natCell x
  room : e[8]? = some (some [(c : Int)])
  index : e[9]? = some (some [(k : Int)])
  size : 10 < e.length

variable {p : Program} {proc : Proc} {w : Weights} {v : Rewards} {n W k c : Nat}
  {base fr : Frame} {e : Store} {b : Buffer Int Bool} {x : Indexed.Vec}

theorem Back.temp (h : Back e n W k c b x) (i : Nat) :
    Back (e.set 10 (some [(i : Int)])) n W k c b x := by
  refine ⟨?_,h.marks.frame (by decide) _,h.chosen.frame (by decide) _,?_,?_,?_⟩ <;>
    simp [List.getElem?_set,h.stride,h.room,h.index,h.size]

theorem Back.lower (h : Back e n W (k+1) c b x) :
    Back (e.set 9 (some [(k : Int)])) n W k c b x := by
  have lt : 9 < e.length := Nat.lt_trans (by decide) h.size
  refine ⟨?_,h.marks.frame (by decide) _,h.chosen.frame (by decide) _,?_,?_,?_⟩ <;>
    simp [List.getElem?_set,h.stride,h.room,h.size,lt]

theorem Back.test (h : Back fr.locals n W (k+1) c b x)
    (index : fr.locals[10]? = some (some [(k : Int)])) (hk : k < n) (hc : c ≤ W) :
    Yields p fr (.bin .eq marker (.num 1)) (bit (readMark W b k c)) := by
  have pos : Yields p fr (.bin .add (.bin .mul (slot 10) (slot 0)) (slot 8))
      (↑(k*(W+1)+c : Nat)) := by
    simpa only [binary,Int.natCast_mul,Int.natCast_add] using
      binaryOp (binaryOp (localRead (p := p) index) (localRead h.stride) .mul) (localRead h.room) .add
  obtain ⟨xs,sx,_,ok⟩ := h.marks
  have act := binaryOp (Segment.indexed pos sx (ok _ (InPlace.address hk (Nat.lt_succ_of_le hc)))) (literal 1) .eq
  unfold readMark
  cases take : b.mark (k*(W+1)+c) <;> rw [take] at act <;> exact act

theorem Back.accept (h : Back e n W (k+1) c b x) (code : BackCode p.procs proc)
    (d : Instance p w v n W) (i : e[10]? = some (some [(k : Int)]))
    (hk : k < n) (fits : w k ≤ c) (base : Frame) :
    ∃ out, Path p (atFrame base 20 e) (atFrame base 21 out) [(0,20)] ∧
      Back out n W (k+1) (c-w k) b (Indexed.put x k 1) ∧
      out[10]? = some (some [(k : Int)]) := by
  let f := atFrame base 20 e
  have pc : At p f proc selectItem := ⟨code.entry,code.takePC⟩
  obtain ⟨xs,sx,lx,ax⟩ := h.chosen
  obtain ⟨ws,sw,aw⟩ := d.data.weights
  have idx := localRead (f := f) (s := 10) (p := p) i
  have sub : Yields p f subtract (↑(c-w k : Nat)) := by
    simpa only [binary,Int.ofNat_sub fits] using
      binaryOp (localRead (f := f) (s := 8) h.room) (observed idx sw (aw k hk)) .sub
  have go := mixed (by decide : 7 ≠ 8) (show k < xs.length by omega) (f := f)
    sx h.room pc rfl idx (literal 1) sub
  have room : 8 < e.length := Nat.lt_trans (by decide) h.size
  refine ⟨_,go,⟨?_,(h.marks.frame (by decide : 7 ≠ 2) _).frame (by decide) _,
    (replaced sx lx ax hk 1).frame (by decide) _,?_,?_,?_⟩,?_⟩ <;>
    simp [f,atFrame,List.getElem?_set,h.stride,h.index,h.size,room,i]
  simpa [h.size] using i

def rankOK (base : Frame) (k : Nat) := ∀ old, base.loops.lookup 17 = some old → (k : Int) < old
def rankFrame (base : Frame) (k : Nat) :=
  setRank (atFrame base 17 []) (k : Int) (decide (0 < k)) revHead

theorem Back.headPath (h : Back e n W k c b x) (code : BackCode p.procs proc)
    (d : Instance p w v n W) (hk : k ≤ n) (hc : c ≤ W) (rank : rankOK base k) :
    Path p (atFrame base 17 e) (atFrame (rankFrame base k) (if 0 < k then 18 else 22) e) [(0,17)] := by
  let f := atFrame base 17 e
  have pc : At p f proc revHead := ⟨code.entry,code.header⟩
  have ir := localRead (p := p) (f := f) (s := 9) h.index
  have cr := localRead (p := p) (f := f) (s := 8) h.room
  have inv : ∀ t ∈ limits, Yields p f t 1 := by
    intro t ht
    simp [limits] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · simpa [binary,bit] using binaryOp (literal 0) ir .le
    · simpa [binary,bit,hk] using binaryOp ir (inputRead d.countVal) .le
    · simpa [binary,bit] using binaryOp (literal 0) cr .le
    · simpa [binary,bit,hc] using binaryOp cr (inputRead d.capVal) .le
  have test : Yields p f (.bin .lt (.num 0) (slot 9)) (bit (decide (0 < k))) := by
    simpa [binary] using binaryOp (literal 0) ir .lt
  have go := loopTest pc rfl inv ir test (by omega) rank
  by_cases live : 0 < k <;> simp only [rankFrame,live,decide_true,decide_false,if_true,if_false] at go ⊢ <;> exact go

theorem nextBackRank (base : Frame) (k : Nat) : rankOK (rankFrame base (k+1)) k := by
  intro old h
  simp only [rankFrame,Nat.zero_lt_succ,decide_true] at h
  have eq : some ((k+1 : Nat) : Int) = some old := h
  cases Option.some.inj eq
  omega

theorem Back.dec (h : Back e n W (k+1) c b x) (code : BackCode p.procs proc)
    (tmp : e[10]? = some (some [(k : Int)])) (base : Frame) :
    ∃ out, Path p (atFrame base 21 e) (atFrame base 17 out) [(0,21)] ∧
      Back out n W k c b x := by
  have pc : At p (atFrame base 21 e) proc move := ⟨code.entry,code.movePC⟩
  exact ⟨_,assign pc rfl (localRead tmp) h.index,h.lower⟩

/-- A successful mathematical restoration determines the machine's decisions.
    A selected mark requires enough remaining capacity, including at zero. -/
theorem recover (code : BackCode p.procs proc) (d : Instance p w v n W)
    (y : Indexed.Vec) (h : Back e n W k c b x)
    (hk : k ≤ n) (hc : c ≤ W) (rank : rankOK base k)
    (result : restore w (readMark W b) k c x = some y) :
    ∃ last out r sites, Path p (atFrame base 17 e) (atFrame last 22 out) sites ∧
      Back out n W 0 r b y ∧ r ≤ W ∧
      4*k+1 ≤ sites.length ∧ sites.length ≤ 5*k+1 := by
  induction k generalizing e c x base with
  | zero =>
    rw [restore] at result
    cases Option.some.inj result
    have path := h.headPath code d hk hc rank
    exact ⟨_,_,_,_,path,h,hc,by decide,by decide⟩
  | succ k ih =>
    let f := rankFrame base (k+1)
    have headStep : Path p (atFrame base 17 e) (atFrame f 18 e) [(0,17)] := by
      simpa only [Nat.zero_lt_succ,if_true] using h.headPath code d hk hc rank
    have pc : At p (atFrame f 18 e) proc prev := ⟨code.entry,code.prevPC⟩
    have rhs : Yields p (atFrame f 18 e) (.bin .sub (slot 9) (.num 1)) (↑k) := by
      simpa [binary] using binaryOp (localRead (p := p) (f := atFrame f 18 e) (s := 9) h.index) (literal 1) .sub
    have sub := Segment.temp pc rfl rhs h.size
    let a := e.set 10 (some [(k : Int)])
    have tmp : a[10]? = some (some [(k : Int)]) := by simp [a,List.getElem?_set,h.size]
    have ready : Back a n W (k+1) c b x := h.temp k
    have testPC : At p (atFrame f 19 a) proc takeTest := ⟨code.entry,code.testPC⟩
    have path := branch testPC rfl (Back.test (fr := atFrame f 19 a) ready tmp hk hc)
    rw [restore] at result
    cases mark : readMark W b k c with
    | false =>
      rw [mark] at result path
      have no : Path p (atFrame f 19 a) (atFrame f 21 a) [(0,19)] := path
      obtain ⟨mid,moveStep,hmid⟩ := ready.dec code tmp f
      obtain ⟨last,out,r,sites,tail,done,bound,lo,up⟩ :=
        ih hmid (by omega) hc (nextBackRank base k) result
      refine ⟨_,_,_,_,(((headStep.thenDo sub).thenDo no).thenDo moveStep).thenDo tail,
        done,bound,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    | true =>
      rw [mark] at result path
      have yes : Path p (atFrame f 19 a) (atFrame f 20 a) [(0,19)] := path
      have fits : w k ≤ c := by
        by_cases ok : w k ≤ c
        · exact ok
        · simp [ok] at result
      simp only [if_true,if_pos fits] at result
      obtain ⟨z,commit,after,kept⟩ := ready.accept code d tmp hk fits f
      obtain ⟨mid,moveStep,hmid⟩ := after.dec code kept f
      obtain ⟨last,out,r,sites,tail,done,bound,lo,up⟩ :=
        ih hmid (by omega) (by omega) (nextBackRank base k) result
      refine ⟨_,_,_,_,((((headStep.thenDo sub).thenDo yes).thenDo commit).thenDo moveStep).thenDo tail,
        done,bound,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem startBack (code : BackCode p.procs proc) (d : Instance p w v n W)
    (h : Prefix e n W n b) (room : 10 < e.length) (fresh : base.loops.lookup 17 = none) :
    ∃ last out, Path p (atFrame base 14 e) (atFrame last 17 out) [(0,14),(0,15),(0,16)] ∧
      Back out n W n W b (fun _ => 0) ∧ rankOK last n := by
  let f := atFrame base 14 e
  let g := filled f 15 7 n 0
  let a := g.locals.set 8 (some [(W : Int)])
  let z := {g with pc := 16, locals := a}
  have size : 7 < f.locals.length := by change 7 < e.length; omega
  have first : Path p f g [(0,14)] :=
    fill (bl := zeroVec) ⟨code.entry,code.vec⟩ rfl (inputRead d.countVal) (literal 0) size
  have widthVal : Yields p g (.bin .sub cap (.num 0)) (↑W) := by
    simpa [binary] using binaryOp (inputRead (f := g) d.capVal) (literal 0) .sub
  have len : g.locals.length = e.length := by simp [g,filled,f,atFrame]
  have second : Path p g z [(0,15)] :=
    Segment.temp (bl := roomInit) ⟨code.entry,code.room⟩ rfl widthVal (by omega)
  have nVal : Yields p z (.bin .sub count (.num 0)) (↑n) := by
    simpa [binary] using binaryOp (inputRead (f := z) d.countVal) (literal 0) .sub
  have avail : 9 < z.locals.length := by simpa [z,a,len] using (show 9 < e.length by omega)
  have third := Segment.temp (show At p z proc kInit from ⟨code.entry,code.index⟩) rfl nVal avail
  refine ⟨g,a.set 9 (some [(n : Int)]),(first.thenDo second).thenDo third,?_,?_⟩
  · have init : Represents g.locals 7 n natCell (fun _ => 0) := by
      refine ⟨List.replicate n 0,?_,by simp,?_⟩
      · simp [g,filled,List.getElem?_set,size]
      · intro i hi; simp [List.getElem?_replicate,hi,natCell]
    have old : Represents g.locals 2 (n*(W+1)) bit b.mark := h.marks.frame (by decide : 7 ≠ 2) _
    have stride : g.locals[0]? = some (some [((W+1 : Nat) : Int)]) := by
      simp [g,filled,f,atFrame,List.getElem?_set,h.stride]
    refine ⟨?_,(old.frame (by decide : 8 ≠ 2) _).frame (by decide) _,
      (init.frame (by decide : 8 ≠ 7) _).frame (by decide) _,?_,?_,?_⟩ <;>
      simp [a,List.getElem?_set,stride,len,room,show 8 < e.length by omega,show 9 < e.length by omega]
  · intro old hit
    change base.loops.lookup 17 = some old at hit
    rw [fresh] at hit; contradiction

theorem endAt (code : BackCode p.procs proc) (s : State) (valid : Valid p s)
    (stack : s.stack = [atFrame base 22 e]) {xs : Cell} (chosen : e[7]? = some (some xs)) :
    ∃ ev t, StackMachine.step p s = some (ev,t) ∧ Result t ⟨[],[xs],t.account⟩ := by
  let f := atFrame base 22 e
  let done := {s with stack := [], answer := some [xs]}
  have pc : At p f proc answer := ⟨code.entry,code.finalPC⟩
  have get : f.locals[7]? = some (some xs) := chosen
  have read : ∃ w, perform p s f [] proc answer (startWork f []) = some (done,w) := by
    simp [perform,answer,List.mapM_cons,slot,cell,readCell,requireSome,get,guard,bind,StateT.bind,
      pure,StateT.pure,Option.bind]
    exact ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := read
  obtain ⟨t,charged,empty,_⟩ := Segment.charged (p := p) (s := done) valid w
  have result : t.answer = some [xs] := by
    have hit : done.account.phases[done.phase]? = some (done.account.phases.get ⟨done.phase,valid.1⟩) :=
      by simp [show done.phase < done.account.phases.length from valid.1]
    simp only [charge,hit,bind,Option.bind,pure] at charged
    cases Option.some.inj charged
    rfl
  refine ⟨w.event,t,?_,empty,result,rfl⟩
  change s.stack = [f] at stack
  simp only [startWork,List.length_cons,List.length_nil] at hw
  simp [StackMachine.step,stack,pc.1,pc.2,hw,charged]

structure Code (ps : List Proc) (proc : Proc) : Prop where
  start : StartCode ps proc
  back : BackCode ps proc

def Optimal (w : Weights) (v : Rewards) (n W : Nat) (r : Report) : Prop :=
  ∃ x : Indexed.Vec, ∃ xs : Cell,
    r.answer = [xs] ∧ xs.length = n ∧ (∀ j, j < n → xs[j]? = some (x j : Int)) ∧
    Knapsack.feasible w n W x ∧
    (∀ y, Knapsack.feasible w n W y → Knapsack.value v n y ≤ Knapsack.value v n x) ∧
    n * low W + 4*n + 10 ≤ r.events.length ∧ r.events.length ≤ n * high W + 5*n + 10

/-- Existence covers termination. The machine supplies the whole report,
    including events and the account. No successful run is assumed. -/
theorem solves (code : Code p.procs proc) (d : Instance p w v n W) :
    ∃ r : Report, check p r = true ∧ Optimal w v n W r := by
  obtain ⟨init,valid⟩ := begun code.start
  obtain ⟨base,e,a,fillPath,tableDone,room,_,_,fresh,aLo,aHi⟩ := computed code.start d
  obtain ⟨enter,env,setupPath,ready,rank⟩ := startBack code.back d tableDone room fresh
  obtain ⟨x,result,feasible,_,best⟩ := restoreOptimal w v n W
  obtain ⟨last,out,c,b,readPath,done,_,bLo,bHi⟩ :=
    recover code.back d x ready (Nat.le_refl _) (Nat.le_refl _) rank result
  obtain ⟨t,es,runs,stack,ok,sites⟩ :=
    ((fillPath.thenDo setupPath).thenDo readPath) (initial p.procs) [] rfl valid
  obtain ⟨xs,chosen,len,values⟩ := done.chosen
  obtain ⟨event,u,edge,empty,answer,_⟩ := endAt code.back t ok stack chosen
  let report : Report := ⟨es ++ [event],[xs],u.account⟩
  have cert : Certified p report :=
    ⟨_,_,init,Segment.append runs (.cons edge (.nil _)),empty,answer,rfl⟩
  refine ⟨report,(StackMachine.exact p report).mpr cert,x,xs,rfl,len,values,feasible,best,?_⟩
  have lengths := congrArg List.length sites
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at lengths
  simp only [report,List.length_append,List.length_cons,List.length_nil]
  omega

theorem uniqueChecked {r s : Report} (a : check p r = true) (b : check p s = true) : r = s :=
  StackMachine.unique ((StackMachine.exact p r).mp a) ((StackMachine.exact p s).mp b)

theorem allReports (code : Code p.procs proc) (d : Instance p w v n W)
    (r : Report) (checked : check p r = true) : Optimal w v n W r := by
  obtain ⟨s,ok,best⟩ := solves code d
  exact uniqueChecked ok checked ▸ best

end ORProof.RollingStep

run_cmd ORProof.audit `ORProof.RollingStep.Back.temp
run_cmd ORProof.audit `ORProof.RollingStep.Back.lower
run_cmd ORProof.audit `ORProof.RollingStep.Back.test
run_cmd ORProof.audit `ORProof.RollingStep.Back.accept
run_cmd ORProof.audit `ORProof.RollingStep.Back.headPath
run_cmd ORProof.audit `ORProof.RollingStep.nextBackRank
run_cmd ORProof.audit `ORProof.RollingStep.Back.dec
run_cmd ORProof.audit `ORProof.RollingStep.recover
run_cmd ORProof.audit `ORProof.RollingStep.startBack
run_cmd ORProof.audit `ORProof.RollingStep.endAt
run_cmd ORProof.audit `ORProof.RollingStep.solves
run_cmd ORProof.audit `ORProof.RollingStep.uniqueChecked
run_cmd ORProof.audit `ORProof.RollingStep.allReports
