/- Load after InPlace, StackSegment and StackStorage. -/

namespace ORProof.RollingStep
open StackMachine Segment InPlace InPlace.Cells InPlace.Selection

def slot (s : Nat) := Term.load (.slot s)
def weight := Term.index (.input 3) (slot 3)
def fit : Block := ⟨.branch (.bin .le weight (slot 5)),9,12⟩
def candidate : Block := ⟨.init 6 false none
    (.bin .add (.index (.slot 1) (.bin .sub (slot 5) weight)) (.index (.input 2) (slot 3))),10,0⟩
def better : Block := ⟨.branch (.bin .lt (.index (.slot 1) (slot 5)) (slot 6)),11,12⟩
def write : Block := ⟨.update (pair 1 2 (slot 3) (slot 0) (slot 5) (slot 6) (.num 1)),12,0⟩

structure Layout (ps : List Proc) (proc : Proc) : Prop where
  entry : ps[0]? = some proc
  first : proc.blocks[8]? = some fit
  second : proc.blocks[9]? = some candidate
  third : proc.blocks[10]? = some better
  fourth : proc.blocks[11]? = some write

abbrev Weights := Nat → Nat
abbrev Rewards := Nat → Int

structure Data (p : Program) (w : Weights) (v : Rewards) (n : Nat) : Prop where
  weights : ∃ xs, p.inputs[3]? = some xs ∧ ∀ j, j < n → xs[j]? = some (w j : Int)
  profits : ∃ ys, p.inputs[2]? = some ys ∧ ∀ j, j < n → ys[j]? = some (v j)

structure Ready (e : Store) (n m i c : Nat) (b : Buffer Int Bool) : Prop where
  row : e[3]? = some (some [(i : Int)])
  stride : e[0]? = some (some [(m : Int)])
  col : e[5]? = some (some [(c : Int)])
  values : Represents e 1 m id b.value
  marks : Represents e 2 (n*m) bit b.mark
  room : 6 < e.length

variable {p : Program} {e : Store} {n m i c : Nat} {b : Buffer Int Bool}
  {w : Weights} {v : Rewards} {fr : Frame} {proc : Proc}

theorem Ready.weightRead (h : Ready fr.locals n m i c b) (d : Data p w v n) (hi : i < n) :
    Yields p fr weight (↑(w i)) := by
  obtain ⟨xs,input,items⟩ := d.weights
  exact observed (localRead h.row) input (items i hi)

theorem Ready.fitRead (h : Ready fr.locals n m i c b) (d : Data p w v n) (hi : i < n) :
    Yields p fr (.bin .le weight (slot 5)) (bit (decide (w i ≤ c))) := by
  simpa [binary] using binaryOp (h.weightRead d hi) (localRead h.col) .le

theorem Ready.offer (h : Ready fr.locals n m i c b) (d : Data p w v n)
    (hi : i < n) (hc : c < m) (fits : w i ≤ c) :
    Yields p fr (.bin .add (.index (.slot 1) (.bin .sub (slot 5) weight))
      (.index (.input 2) (slot 3))) (b.value (c-w i) + v i) := by
  obtain ⟨xs,input,items⟩ := d.profits
  have reward := observed (p := p) (f := fr) (localRead h.row) input (items i hi)
  have pos : Yields p fr (.bin .sub (slot 5) weight) (↑(c-w i : Nat)) := by
    simpa [binary,Int.ofNat_sub fits] using binaryOp (localRead h.col) (h.weightRead d hi) .sub
  obtain ⟨a,atSlot,_,values⟩ := h.values
  exact binaryOp (Segment.indexed pos atSlot (values _ (by omega))) reward .add

theorem Ready.test (h : Ready fr.locals n m i c b) (hc : c < m)
    {x : Int} (saved : fr.locals[6]? = some (some [x])) :
    Yields p fr (.bin .lt (.index (.slot 1) (slot 5)) (slot 6)) (bit (decide (b.value c < x))) := by
  obtain ⟨a,atSlot,_,values⟩ := h.values
  exact binaryOp (Segment.indexed (localRead h.col) atSlot (values _ hc)) (localRead saved) .lt

theorem Ready.save (h : Ready e n m i c b) (x : Int) :
    Ready (e.set 6 (some [x])) n m i c b := by
  refine ⟨?_,?_,?_,h.values.frame (by decide) _,h.marks.frame (by decide) _,?_⟩ <;>
    simp [List.getElem?_set,h.row,h.stride,h.col,h.room]

def atFrame (base : Frame) (pc : Nat) (env : Store) : Frame :=
  {base with proc := 0, pc, locals := env}

def visits (w : Weights) (v : Rewards) (i c : Nat) (b : Buffer Int Bool) : List (Nat × Nat) :=
  if w i ≤ c then
    if b.value c < b.value (c-w i) + v i then [(0,8),(0,9),(0,10),(0,11)]
    else [(0,8),(0,9),(0,10)]
  else [(0,8)]

def advance (w : Weights) (v : Rewards) (m i c : Nat) (b : Buffer Int Bool) :=
  InPlace.update m (decideCell w v) (improves w v) i c b

/-- All three paths rejoin at the increment instruction. No premise about the
    candidate slot or the result of either branch is required. -/
theorem execute (code : Layout p.procs proc) (data : Data p w v n)
    (h : Ready e n m i c b) (hi : i < n) (hc : c < m) (base : Frame) :
    ∃ out, Path p (atFrame base 8 e) (atFrame base 12 out) (visits w v i c b) ∧
      Ready out n m i c (advance w v m i c b) ∧
      ∀ u, u ≠ 1 → u ≠ 2 → u ≠ 6 → out[u]? = e[u]? := by
  have start : At p (atFrame base 8 e) proc fit := ⟨code.entry,code.first⟩
  have check := branch start rfl (Ready.fitRead (fr := atFrame base 8 e) h data hi)
  by_cases fits : w i ≤ c
  case neg =>
    simp only [fits,decide_false,bit,Bool.false_eq_true,if_false,bne_self_eq_false] at check
    have skip : advance w v m i c b = b := by simp [advance,InPlace.update,improves,fits]
    exact ⟨e,by simpa only [visits,if_neg fits] using check,skip.symm ▸ h,by simp⟩
  have enter : Path p (atFrame base 8 e) (atFrame base 9 e) [(0,8)] := by
    simp only [fits,decide_true] at check
    exact check
  let x := b.value (c-w i) + v i
  let a := e.set 6 (some [x])
  have init : At p (atFrame base 9 e) proc candidate := ⟨code.entry,code.second⟩
  have put : Path p (atFrame base 9 e) (atFrame base 10 a) [(0,9)] :=
    temp init rfl (Ready.offer (fr := atFrame base 9 e) h data hi hc fits) h.room
  have saved : a[6]? = some (some [x]) := by simp [a,List.getElem?_set,h.room]
  have now : Ready a n m i c b := h.save x
  have compare : At p (atFrame base 10 a) proc better := ⟨code.entry,code.third⟩
  have choice := branch compare rfl (Ready.test (fr := atFrame base 10 a) now hc saved)
  by_cases gain : b.value c < x
  case neg =>
    have stop : Path p (atFrame base 10 a) (atFrame base 12 a) [(0,10)] := by
      simp only [gain,decide_false] at choice
      exact choice
    have skip : advance w v m i c b = b := by
      simp [advance,InPlace.update,improves,fits,show ¬ b.value c < b.value (c-w i)+v i from gain]
    refine ⟨a,?_,skip.symm ▸ now,?_⟩
    · rw [visits,if_pos fits,if_neg gain]
      exact (enter.thenDo put).thenDo stop
    · intro u _ _ other
      simp [a,List.getElem?_set,Ne.symm other]
  have go : Path p (atFrame base 10 a) (atFrame base 11 a) [(0,10)] := by
    simp only [gain,decide_true] at choice
    exact choice
  have doWrite : At p (atFrame base 11 a) proc write := ⟨code.entry,code.fourth⟩
  obtain ⟨out,path,values,marks,len,frame⟩ := paired (by decide : 1 ≠ 2) hi hc
    (f := atFrame base 11 a) now.values now.marks x true doWrite
    (show write.instr = .update (pair 1 2 (slot 3) (slot 0) (slot 5) (slot 6) (.num 1)) from rfl)
    (localRead now.row) (localRead now.stride) (localRead now.col) (localRead saved) (literal 1)
  refine ⟨out,?_,?_,?_⟩
  · rw [visits,if_pos fits,if_pos gain]
    exact ((enter.thenDo put).thenDo go).thenDo path
  · have take : advance w v m i c b =
        ⟨fun u => if u = c then x else b.value u,
         fun u => if u = i*m+c then true else b.mark u⟩ := by
      simp [advance,InPlace.update,improves,decideCell,fits,
        show b.value c < b.value (c-w i)+v i from gain,x]
    rw [take]
    exact ⟨(frame 3 (by decide) (by decide)).trans now.row,
      (frame 0 (by decide) (by decide)).trans now.stride,
      (frame 5 (by decide) (by decide)).trans now.col,values,marks,len.symm ▸ now.room⟩
  · intro u us ut other
    rw [frame u us.symm ut.symm]
    simp [atFrame,a,List.getElem?_set,Ne.symm other]

end ORProof.RollingStep

namespace ORProof.RollingStep
open StackMachine Segment

def invoke : Block := ⟨.call 5 1 [slot 4] false,8,0⟩
def cap := Term.load (.input 0)
def leave : Block := ⟨.ret (.bin .sub cap (slot 0)),0,0⟩
def column : Proc :=
  ⟨1,1,[(0,true)],[.bin .le (slot 0) cap],
    [.bin .both (.bin .le (.num 0) .result) (.bin .le .result cap)],
    false,some (.num 0),0,[leave]⟩

def child (j : Nat) : Frame :=
  {proc := 1, pc := 0, locals := [some [(j : Int)]], target := 5, rank := some 0}

structure CallSite (ps : List Proc) (proc : Proc) : Prop where
  entry : ps[0]? = some proc
  callee : ps[1]? = some column
  level : 1 < proc.level
  block : proc.blocks[7]? = some invoke

variable {p : Program} {proc : Proc} {j W : Nat} {e : Store}

private theorem changed {α : Type} (m : Work → α × Work) (a : Work) :
    (modifyGet m : Eval α) a = some (m a) := rfl

theorem enterColumn (code : CallSite p.procs proc) (capVal : p.inputs[0]? = some [(W : Int)])
    (hj : j ≤ W) (a : Work) :
    ∃ b, enter p 1 5 [↑j] a = some (child j,b) ∧ Keeps a b := by
  simp [enter,code.callee,column,requireSome,validate,List.forM,ForIn.forIn,put,
    value,evalTerm,readCell,cap,slot,modifyCounts,changeEvent,modify,Option.mapM,guard,
    bind,StateT.bind,pure,StateT.pure,Option.bind,binary,bit,capVal,hj,changed]
  exact ⟨_,⟨rfl,rfl⟩,rfl,rfl⟩

theorem leaveColumn (capVal : p.inputs[0]? = some [(W : Int)]) (hj : j ≤ W)
    (caller : Frame) (room : 5 < caller.locals.length)
    (st : State) (rest : List Frame) (a : Work) :
    ∃ b, perform p st (child j) (caller :: rest) column leave a =
      some (back st {caller with locals := caller.locals.set 5 (some [((W-j : Nat) : Int)])} rest,b)
      ∧ Keeps a b := by
  have lo : (0 : Int) ≤ W - j := by omega
  have top : (W : Int) - j ≤ W := by omega
  simp [perform,column,child,leave,requireSome,validate,List.forM,ForIn.forIn,put,
    value,evalTerm,readCell,cap,slot,modifyCounts,changeEvent,modify,guard,room,
    bind,StateT.bind,pure,StateT.pure,Option.bind,binary,bit,capVal,changed,lo,top,Int.not_lt.mpr lo, Int.not_lt.mpr top,Int.ofNat_sub hj]
  all_goals first | rfl | exact ⟨rfl,rfl⟩

theorem callPath (code : CallSite p.procs proc) (capVal : p.inputs[0]? = some [(W : Int)])
    (hj : j ≤ W) (loop : e[4]? = some (some [(j : Int)])) (room : 5 < e.length) (base : Frame) :
    Path p (atFrame base 7 e) (atFrame base 8 (e.set 5 (some [((W-j : Nat) : Int)])))
      [(0,7),(1,0)] := by
  intro s rest stack valid
  let fr := atFrame base 7 e
  let next := atFrame base 8 e
  have atCall : At p fr proc invoke := ⟨code.entry,code.block⟩
  obtain ⟨a,read,ka⟩ := localRead (f := fr) (p := p) (s := 4) loop (startWork fr rest)
  obtain ⟨b,entering,kb⟩ := enterColumn code capVal hj a
  have inside := (List.getElem?_eq_some_iff.mp code.callee).choose
  rw [valid.2] at inside
  let calls := s.account.calls
  let count := calls.get ⟨1,inside⟩
  have readCount : s.account.calls[1]? = some count := by simp [count,calls,inside]
  let pushed : State := {s with
    account := {s.account with calls := calls.set 1 (count+1)}
    stack := child j :: next :: rest}
  have ok : Valid p pushed := ⟨valid.1, by simp [pushed,calls,valid.2]⟩
  have effect : perform p s fr rest proc invoke (startWork fr rest) = some (pushed,b) := by
    have level : column.level < proc.level := code.level
    simp [perform,invoke,slot,List.mapM_cons,bind,StateT.bind,pure,StateT.pure,read,
      Option.bind,entering,requireSome,code.callee,level,guard,readCount]
    rfl
  obtain ⟨t,first,mid,vt⟩ := transition atCall stack ok effect
  have ret : At p (child j) column leave := ⟨code.callee,rfl⟩
  obtain ⟨z,backward,kz⟩ := leaveColumn capVal hj next room t rest
    (startWork (child j) (next :: rest))
  have again : Valid p (back t {next with locals := e.set 5 (some [((W-j : Nat) : Int)])} rest) := vt
  obtain ⟨u,last,us,uv⟩ := transition ret (rest := next :: rest) mid again backward
  refine ⟨u,[b.event,z.event],.cons first (.cons last (.nil _)),us,uv,?_⟩
  have keep := ka.trans kb
  simp only [List.map_cons,List.map_nil,keep.1,keep.2,kz.1,kz.2]
  rfl

open InPlace InPlace.Cells InPlace.Selection

def head : Block := ⟨.loop (.bin .lt (slot 4) (slot 0)) [.bin .le (slot 4) (slot 0)]
  (.bin .sub (slot 0) (slot 4)),7,13⟩
def inc : Block := ⟨.update [⟨4,none,.bin .add (slot 4) (.num 1)⟩],6,0⟩

structure LoopCode (ps : List Proc) (proc : Proc) : Prop where
  body : Layout ps proc
  call : CallSite ps proc
  header : proc.blocks[6]? = some head
  advancePC : proc.blocks[12]? = some inc

structure Row (e : Store) (n W i j : Nat) (b : Buffer Int Bool) : Prop where
  row : e[3]? = some (some [(i : Int)])
  stride : e[0]? = some (some [((W+1 : Nat) : Int)])
  counter : e[4]? = some (some [(j : Int)])
  values : Represents e 1 (W+1) id b.value
  marks : Represents e 2 (n*(W+1)) bit b.mark
  room : 6 < e.length

variable {w : Weights} {v : Rewards} {n i : Nat} {b : Buffer Int Bool}

theorem Row.afterCall (h : Row e n W i j b) (c : Nat) :
    Ready (e.set 5 (some [(c : Int)])) n (W+1) i c b := by
  have hc : 5 < e.length := Nat.lt_trans (by decide) h.room
  refine ⟨?_,?_,?_,h.values.frame (by decide) _,h.marks.frame (by decide) _,?_⟩ <;>
    simp [List.getElem?_set,h.row,h.stride,h.room,hc]

def bodySites (w : Weights) (v : Rewards) (W i j : Nat) (b : Buffer Int Bool) :=
  [(0,7),(1,0)] ++ visits w v i (W-j) b ++ [(0,12)]

theorem body (code : LoopCode p.procs proc) (data : Data p w v n)
    (capVal : p.inputs[0]? = some [(W : Int)]) (h : Row e n W i j b) (hi : i < n)
    (hj : j ≤ W) (base : Frame) :
    ∃ out, Path p (atFrame base 7 e) (atFrame base 6 out) (bodySites w v W i j b) ∧
      Row out n W i (j+1) (advance w v (W+1) i (W-j) b) ∧
      ∀ u, 6 < u → out[u]? = e[u]? := by
  have call := callPath code.call capVal hj h.counter (Nat.lt_trans (by decide) h.room) base
  obtain ⟨a,path,ok,same⟩ := execute code.body data (h.afterCall (W-j)) hi (by omega) base
  have jval : a[4]? = some (some [(j : Int)]) := by
    rw [same 4 (by decide) (by decide) (by decide)]
    simp [List.getElem?_set,h.counter]
  have endAt : At p (atFrame base 12 a) proc inc := ⟨code.body.entry,code.advancePC⟩
  have next : Yields p (atFrame base 12 a) (.bin .add (slot 4) (.num 1)) (↑(j+1 : Nat)) := by
    simpa [binary] using binaryOp (localRead (f := atFrame base 12 a) (p := p) (s := 4) jval) (literal 1) .add
  have go := assign endAt rfl next jval
  refine ⟨a.set 4 (some [((j+1 : Nat) : Int)]),(call.thenDo path).thenDo go,?_,?_⟩
  · have room := ok.room
    have lt : 4 < a.length := by omega
    refine ⟨?_,?_,?_,ok.values.frame (by decide) _,ok.marks.frame (by decide) _,?_⟩ <;>
      simp [List.getElem?_set,ok.row,ok.stride,room,lt]
  · intro u hu
    simp only [List.getElem?_set, if_neg (show 4 ≠ u by omega)]
    rw [same u (by omega) (by omega) (by omega)]
    simp [List.getElem?_set,show 5 ≠ u by omega]

def ranked (base : Frame) (W j : Nat) : Prop :=
  ∀ old, base.loops.lookup 6 = some old → ((W+1-j : Nat) : Int) < old

def cut (base : Frame) (W j : Nat) (take : Bool) :=
  setRank (atFrame base 6 []) (↑(W+1-j : Nat)) take head

theorem checkHead (code : LoopCode p.procs proc) (h : Row e n W i j b)
    (hj : j ≤ W+1) {base : Frame} (rank : ranked base W j) :
    Path p (atFrame base 6 e)
      (atFrame (cut base W j (decide (j < W+1))) (if j < W+1 then 7 else 13) e) [(0,6)] := by
  let fr := atFrame base 6 e
  have atPC : At p fr proc head := ⟨code.body.entry,code.header⟩
  have l := localRead (f := fr) (p := p) (s := 4) h.counter
  have r := localRead (f := fr) (p := p) (s := 0) h.stride
  have inv : Yields p fr (.bin .le (slot 4) (slot 0)) 1 := by
    simpa [binary,bit,show (j : Int) ≤ W+1 by omega] using binaryOp l r .le
  have dist : Yields p fr (.bin .sub (slot 0) (slot 4)) (↑(W+1-j : Nat)) := by
    simpa only [binary,Int.ofNat_sub hj] using binaryOp r l .sub
  have test : Yields p fr (.bin .lt (slot 4) (slot 0)) (bit (decide (j < W+1))) := by
    simpa [binary,show ((j : Int) < W+1) = (j < W+1) by apply propext; omega] using binaryOp l r .lt
  have go := loopTest atPC rfl (by simpa using inv) dist test (by omega) rank
  by_cases live : j < W+1 <;> simp only [live,decide_true,decide_false,if_true,if_false] at go ⊢ <;> exact go

theorem progress {base : Frame} (live : j < W+1) : ranked (cut base W j true) W (j+1) := by
  intro old h
  have eq : some ((W+1-j : Nat) : Int) = some old := h
  cases Option.some.inj eq
  omega

theorem clear (base : Frame) (W j : Nat) (take : Bool) :
    (cut base W j take).loops.filter (fun x => x.1 != 6) =
      base.loops.filter (fun x => x.1 != 6) := by
  cases take <;> simp [cut,setRank,atFrame,List.filter_filter]

theorem bounds (w : Weights) (v : Rewards) (W i j : Nat) (b : Buffer Int Bool) :
    4 ≤ (bodySites w v W i j b).length ∧ (bodySites w v W i j b).length ≤ 7 := by
  unfold bodySites visits
  split <;> try split
  all_goals decide

def scan (w : Weights) (v : Rewards) (W i : Nat) (seed : Buffer Int Bool) (j : Nat) :=
  inner (descending (W+1)) (decideCell w v) (improves w v) i seed j

/-- From any valid cut in the row, the emitted machine finishes at block 13.
    The instruction bound includes the last, false loop test. -/
theorem finish (code : LoopCode p.procs proc) (data : Data p w v n)
    (capVal : p.inputs[0]? = some [(W : Int)]) (hi : i < n) (seed : Buffer Int Bool)
    (remaining : Nat) {base : Frame} (hj : j + remaining = W+1)
    (h : Row e n W i j (scan w v W i seed j)) (rank : ranked base W j) :
    ∃ out sites, Path p (atFrame base 6 e) (atFrame (cut base W (W+1) false) 13 out) sites ∧
      Row out n W i (W+1) (scan w v W i seed (W+1)) ∧
      (∀ u, 6 < u → out[u]? = e[u]?) ∧
      5*remaining+1 ≤ sites.length ∧ sites.length ≤ 8*remaining+1 := by
  induction remaining generalizing e j base with
  | zero =>
    have eq : j = W+1 := by omega
    subst j
    have path := checkHead code h (by omega) rank
    simp only [Nat.lt_irrefl,decide_false,if_false] at path
    exact ⟨e,_,path,h,by simp,by decide,by decide⟩
  | succ left ih =>
    have live : j < W+1 := by omega
    have path := checkHead code h (by omega) rank
    rw [if_pos live,decide_eq_true live] at path
    obtain ⟨a,part,ok,stable⟩ := body code data capVal h hi (by omega) (cut base W j true)
    have ready : Row a n W i (j+1) (scan w v W i seed (j+1)) := ok
    obtain ⟨out,sites,tail,done,other,lo,up⟩ :=
      ih (base := cut base W j true) (j := j+1) (by omega) ready (progress live)
    have exit : atFrame (cut (cut base W j true) W (W+1) false) 13 out =
        atFrame (cut base W (W+1) false) 13 out := by
      simp [atFrame,cut,setRank,List.filter_filter]
    rw [exit] at tail
    refine ⟨out,_,(path.thenDo part).thenDo tail,done,?_,?_⟩
    · exact fun u hu => (other u hu).trans (stable u hu)
    · have range := bounds w v W i j (scan w v W i seed j)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

/-- Substitute the mathematical prefix. The result can be used as the
    invariant at the next item, without a pointwise assumption on columns. -/
theorem nextRow (code : LoopCode p.procs proc) (data : Data p w v n)
    (capVal : p.inputs[0]? = some [(W : Int)]) (hi : i < n)
    {base : Frame} (fresh : base.loops.lookup 6 = none)
    (h : Row e n W i 0 (packed w v i W)) :
    ∃ out sites, Path p (atFrame base 6 e) (atFrame (cut base W (W+1) false) 13 out) sites ∧
      Row out n W i (W+1) (packed w v (i+1) W) ∧
      (∀ u, 6 < u → out[u]? = e[u]?) ∧
      5*(W+1)+1 ≤ sites.length ∧ sites.length ≤ 8*(W+1)+1 := by
  have rank : ranked base W 0 := by simp [ranked,fresh]
  exact finish code data capVal hi (packed w v i W) (W+1) (j := 0) (by omega) h rank

end ORProof.RollingStep

namespace ORProof.RollingStep
open StackMachine Segment InPlace InPlace.Cells InPlace.Selection

def count := Term.load (.input 1)
def outerHead : Block := ⟨.loop (.bin .lt (slot 3) count) [.bin .le (slot 3) count]
  (.bin .sub count (slot 3)),5,14⟩
def reset : Block := ⟨.init 4 false none (.num 0),6,0⟩
def nextItem : Block := ⟨.update [⟨3,none,.bin .add (slot 3) (.num 1)⟩],4,0⟩

structure TableCode (ps : List Proc) (proc : Proc) : Prop where
  row : LoopCode ps proc
  header : proc.blocks[4]? = some outerHead
  resetPC : proc.blocks[5]? = some reset
  nextPC : proc.blocks[13]? = some nextItem

structure Instance (p : Program) (w : Weights) (v : Rewards) (n W : Nat) : Prop where
  data : Data p w v n
  capVal : p.inputs[0]? = some [(W : Int)]
  countVal : p.inputs[1]? = some [(n : Int)]

structure Prefix (e : Store) (n W i : Nat) (b : Buffer Int Bool) : Prop where
  row : e[3]? = some (some [(i : Int)])
  stride : e[0]? = some (some [((W+1 : Nat) : Int)])
  values : Represents e 1 (W+1) id b.value
  marks : Represents e 2 (n*(W+1)) bit b.mark
  room : 6 < e.length

variable {p : Program} {proc : Proc} {w : Weights} {v : Rewards} {n W i : Nat}
  {base : Frame} {e : Store} {b : Buffer Int Bool}

theorem Prefix.reset (h : Prefix e n W i b) : Row (e.set 4 (some [0])) n W i 0 b := by
  have lt : 4 < e.length := Nat.lt_trans (by decide) h.room
  refine ⟨?_,?_,?_,h.values.frame (by decide) _,h.marks.frame (by decide) _,?_⟩ <;>
    simp [List.getElem?_set,h.row,h.stride,lt,h.room]

theorem Row.next (h : Row e n W i (W+1) b) :
    Prefix (e.set 3 (some [((i+1 : Nat) : Int)])) n W (i+1) b := by
  have lt : 3 < e.length := Nat.lt_trans (by decide) h.room
  refine ⟨?_,?_,h.values.frame (by decide) _,h.marks.frame (by decide) _,?_⟩ <;>
    simp [List.getElem?_set,h.stride,lt,h.room]

def outerCut (base : Frame) (n i : Nat) (take : Bool) :=
  setRank (atFrame base 4 []) (↑(n-i : Nat)) take outerHead

def loopReady (base : Frame) (n i : Nat) : Prop :=
  base.loops.lookup 6 = none ∧ ∀ old, base.loops.lookup 4 = some old → ((n-i : Nat) : Int) < old

theorem itemTest (code : TableCode p.procs proc) (data : Instance p w v n W)
    (h : Prefix e n W i b) (hi : i ≤ n) (rank : loopReady base n i) :
    Path p (atFrame base 4 e)
      (atFrame (outerCut base n i (decide (i < n))) (if i < n then 5 else 14) e) [(0,4)] := by
  let fr := atFrame base 4 e
  have atPC : At p fr proc outerHead := ⟨code.row.body.entry,code.header⟩
  have l := localRead (f := fr) (p := p) (s := 3) h.row
  have r := inputRead (f := fr) data.countVal
  have inv : Yields p fr (.bin .le (slot 3) count) 1 := by
    simpa [binary,bit,hi] using binaryOp l r .le
  have dist : Yields p fr (.bin .sub count (slot 3)) (↑(n-i : Nat)) := by
    simpa only [binary,Int.ofNat_sub hi] using binaryOp r l .sub
  have test : Yields p fr (.bin .lt (slot 3) count) (bit (decide (i < n))) := by
    simpa [binary] using binaryOp l r .lt
  have go := loopTest atPC rfl (by simpa using inv) dist test (by omega) rank.2
  by_cases live : i < n <;> simp only [live,decide_true,decide_false,if_true,if_false] at go ⊢ <;> exact go

theorem fresh (h : loopReady base n i) :
    (outerCut base n i true).loops.lookup 6 = none := by
  change (base.loops.filter (fun x => x.1 != 4)).lookup 6 = none
  rw [lookupOutside (by decide : 6 ≠ 4),h.1]

def afterRow (base : Frame) (n W i : Nat) := cut (outerCut base n i true) W (W+1) false

theorem nextRank (base : Frame) (W : Nat) (hi : i < n) :
    loopReady (afterRow base n W i) n (i+1) := by
  refine ⟨lookupCleared _ _,?_⟩
  intro old h
  change ((outerCut base n i true).loops.filter (fun x => x.1 != 6)).lookup 4 = some old at h
  rw [lookupOutside (by decide : 4 ≠ 6)] at h
  have eq : some ((n-i : Nat) : Int) = some old := h
  cases Option.some.inj eq
  omega

def low (W : Nat) := 5*(W+1)+4
def high (W : Nat) := 8*(W+1)+4

theorem table (code : TableCode p.procs proc) (data : Instance p w v n W)
    (left : Nat) (hi : i + left = n) (rank : loopReady base n i)
    (h : Prefix e n W i (packed w v i W)) :
    ∃ last out sites, Path p (atFrame base 4 e) (atFrame last 14 out) sites ∧
      Prefix out n W n (packed w v n W) ∧
      last.loops.lookup 4 = none ∧ last.loops.lookup 6 = none ∧
      last.loops.lookup 17 = base.loops.lookup 17 ∧
      (∀ u, 6 < u → out[u]? = e[u]?) ∧
      left * low W + 1 ≤ sites.length ∧ sites.length ≤ left * high W + 1 := by
  induction left generalizing base e i with
  | zero =>
    have eq : i = n := by omega
    subst i
    have stop := itemTest code data h (by omega) rank
    simp only [Nat.lt_irrefl,decide_false,if_false] at stop
    refine ⟨_,e,_,stop,h,lookupCleared _ _,?_,lookupOutside (by decide : 17 ≠ 4),by simp,by simp,by simp⟩
    change (base.loops.filter (fun x => x.1 != 4)).lookup 6 = none
    rw [lookupOutside (by decide : 6 ≠ 4),rank.1]
  | succ left ih =>
    have live : i < n := by omega
    have test := itemTest code data h (by omega) rank
    rw [if_pos live,decide_eq_true live] at test
    have initPC : At p (atFrame (outerCut base n i true) 5 e) proc reset :=
      ⟨code.row.body.entry,code.resetPC⟩
    have init := Segment.zero initPC (show reset.instr = .init 4 false none (.num 0) from rfl)
      (Nat.lt_trans (by decide) h.room)
    obtain ⟨a,steps,run,ready,stable,minRow,maxRow⟩ :=
      nextRow code.row data.data data.capVal live (fresh rank) h.reset
    let fr := atFrame (afterRow base n W i) 13 a
    have endPC : At p fr proc nextItem := ⟨code.row.body.entry,code.nextPC⟩
    have val : Yields p fr (.bin .add (slot 3) (.num 1)) (↑(i+1 : Nat)) := by
      simpa [binary] using binaryOp (localRead (f := fr) (p := p) (s := 3) ready.row) (literal 1) .add
    have update := assign endPC rfl val ready.row
    obtain ⟨last,out,sites,tail,done,clear4,clear6,outer,rest,lo,up⟩ :=
      ih (by omega : i+1 + left = n) (nextRank base W live) ready.next
    refine ⟨last,out,_,(((test.thenDo init).thenDo run).thenDo update).thenDo tail,
      done,clear4,clear6,?_,?_,?_⟩
    · rw [outer]
      change ((outerCut base n i true).loops.filter (fun x => x.1 != 6)).lookup 17 = _
      rw [lookupOutside (by decide : 17 ≠ 6)]
      exact lookupOutside (by decide : 17 ≠ 4)
    · intro u hu
      rw [rest u hu]
      simp [List.getElem?_set,show 3 ≠ u by omega,stable u hu,show 4 ≠ u by omega]
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
      unfold low high at *
      omega

end ORProof.RollingStep

namespace ORProof.RollingStep
open StackMachine Segment InPlace InPlace.Cells InPlace.Selection

def width := Term.bin .add cap (.num 1)
def total := Term.bin .mul count width
def putWidth : Block := ⟨.init 0 false none width,1,0⟩
def putValues : Block := ⟨.init 1 true (some width) (.bin .sub (.num 0) (.num 0)),2,0⟩
def putMarks : Block := ⟨.init 2 true (some total) (.num 0),3,0⟩
def putIndex : Block := ⟨.init 3 false none (.num 0),4,0⟩

structure StartCode (ps : List Proc) (proc : Proc) : Prop where
  table : TableCode ps proc
  slots : proc.slots = 11
  entry : proc.entry = 0
  params : proc.params = []
  pre : proc.pre = []
  rank : proc.rank = none
  first : proc.blocks[0]? = some putWidth
  second : proc.blocks[1]? = some putValues
  third : proc.blocks[2]? = some putMarks
  fourth : proc.blocks[3]? = some putIndex

def blank : Frame := {proc := 0, pc := 0, locals := List.replicate 11 none}
def initial (ps : List Proc) : State :=
  {stack := [blank], account := {calls := (List.replicate ps.length 0).set 0 1}}

variable {p : Program} {proc : Proc} {w : Weights} {v : Rewards} {n W : Nat}

theorem begun (code : StartCode p.procs proc) :
    start p = some (initial p.procs) ∧ Valid p (initial p.procs) := by
  constructor
  · simp [start,code.table.row.body.entry,code.slots,code.entry,code.params,code.pre,code.rank,guard]
    rfl
  · exact ⟨by change 3 < 6; decide,by simp [initial]⟩

theorem readWidth (d : Instance p w v n W) (f : Frame) : Yields p f width (↑(W+1 : Nat)) := by
  simpa [binary] using binaryOp (inputRead (f := f) d.capVal) (literal 1) .add

def setupSites : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3)]

theorem setup (code : StartCode p.procs proc) (d : Instance p w v n W) :
    ∃ base e, Path p blank (atFrame base 4 e) setupSites ∧ loopReady base n 0 ∧
      Prefix e n W 0 (packed w v 0 W) ∧ e.length = 11 ∧ base.loops.lookup 17 = none := by
  have hp := code.table.row.body.entry
  let f := {blank with pc := 1, locals := blank.locals.set 0 (some [((W+1 : Nat) : Int)])}
  let g := filled f 2 1 (W+1) 0
  let h := filled g 3 2 (n*(W+1)) 0
  have a : Path p blank f [(0,0)] :=
    temp (bl := putWidth) ⟨hp,code.first⟩ rfl (readWidth d _) (by decide)
  have b : Path p f g [(0,1)] :=
    fill (bl := putValues) ⟨hp,code.second⟩ rfl (readWidth d _)
      (binaryOp (literal 0) (literal 0) .sub) (by simp [f,blank])
  have sz : Yields p g total (↑(n*(W+1) : Nat)) := by
    simpa only [binary,Int.natCast_mul] using binaryOp (inputRead d.countVal) (readWidth d g) .mul
  have c : Path p g h [(0,2)] :=
    fill (bl := putMarks) ⟨hp,code.third⟩ rfl sz (literal 0) (by simp [g,filled,f,blank])
  have last := Segment.zero (show At p h proc putIndex from ⟨hp,code.fourth⟩)
    (show putIndex.instr = .init 3 false none (.num 0) from rfl) (by simp [h,g,filled,f,blank])
  refine ⟨h,h.locals.set 3 (some [0]),((a.thenDo b).thenDo c).thenDo last,?_,?_,rfl,rfl⟩
  · exact ⟨rfl,by intro old hit; cases hit⟩
  · refine ⟨rfl,rfl,⟨List.replicate (W+1) 0,rfl,by simp,?_⟩,
      ⟨List.replicate (n*(W+1)) 0,rfl,by simp,?_⟩,?_⟩
    · intro j hj; simp [List.getElem?_replicate,hj,packed,outer]
    · intro j hj; simp [List.getElem?_replicate,hj,packed,outer,bit]
    · change 6 < 11; decide

theorem computed (code : StartCode p.procs proc) (d : Instance p w v n W) :
    ∃ last out sites, Path p blank (atFrame last 14 out) sites ∧
      Prefix out n W n (packed w v n W) ∧ 10 < out.length ∧
      last.loops.lookup 4 = none ∧ last.loops.lookup 6 = none ∧ last.loops.lookup 17 = none ∧
      n * low W + 5 ≤ sites.length ∧ sites.length ≤ n * high W + 5 := by
  obtain ⟨base,e,pre,rank,h,len,fresh17⟩ := setup code d
  obtain ⟨last,out,sites,path,done,four,six,outer,same,lo,up⟩ :=
    table code.table d n (i := 0) (by omega) rank h
  have size : 10 < out.length := by
    have x := same 10 (by decide)
    simp [show 10 < e.length by omega] at x
    exact (List.getElem?_eq_some_iff.mp x).choose
  refine ⟨_,_,_,pre.thenDo path,done,size,four,six,outer.trans fresh17,?_⟩
  simp only [List.length_append,setupSites,List.length_cons,List.length_nil]
  omega

end ORProof.RollingStep

run_cmd ORProof.audit `ORProof.RollingStep.Ready.weightRead
run_cmd ORProof.audit `ORProof.RollingStep.Ready.fitRead
run_cmd ORProof.audit `ORProof.RollingStep.Ready.offer
run_cmd ORProof.audit `ORProof.RollingStep.Ready.test
run_cmd ORProof.audit `ORProof.RollingStep.Ready.save
run_cmd ORProof.audit `ORProof.RollingStep.execute
run_cmd ORProof.audit `ORProof.RollingStep.enterColumn
run_cmd ORProof.audit `ORProof.RollingStep.leaveColumn
run_cmd ORProof.audit `ORProof.RollingStep.callPath
run_cmd ORProof.audit `ORProof.RollingStep.Row.afterCall
run_cmd ORProof.audit `ORProof.RollingStep.body
run_cmd ORProof.audit `ORProof.RollingStep.checkHead
run_cmd ORProof.audit `ORProof.RollingStep.progress
run_cmd ORProof.audit `ORProof.RollingStep.clear
run_cmd ORProof.audit `ORProof.RollingStep.bounds
run_cmd ORProof.audit `ORProof.RollingStep.finish
run_cmd ORProof.audit `ORProof.RollingStep.nextRow
run_cmd ORProof.audit `ORProof.RollingStep.Prefix.reset
run_cmd ORProof.audit `ORProof.RollingStep.Row.next
run_cmd ORProof.audit `ORProof.RollingStep.itemTest
run_cmd ORProof.audit `ORProof.RollingStep.fresh
run_cmd ORProof.audit `ORProof.RollingStep.nextRank
run_cmd ORProof.audit `ORProof.RollingStep.table
run_cmd ORProof.audit `ORProof.RollingStep.begun
run_cmd ORProof.audit `ORProof.RollingStep.readWidth
run_cmd ORProof.audit `ORProof.RollingStep.setup
run_cmd ORProof.audit `ORProof.RollingStep.computed
