/- Decompose an arbitrary walk. Charge the actual successor, including
   unpreferred actions, without relying on an enumerated path tree. -/
namespace ORProof.Meter
open StackMachine StackPaths Segment AllActions

def rounds : List Mark → Nat
  | [] => 0
  | e :: es => (if e.pick.isSome then 1 else 0) + rounds es

def candidates : List Mark → Nat
  | [] => 0
  | e :: es => (match e.pick with | some q => q.allowed.length | none => 0) + candidates es

variable {p : Program} {f g : Frame} {s t : State} {path : StackPaths.Path}
  {bl : Block} {proc : Proc}

theorem paid {w : Work} (ok : Valid p s) (eq : charge s w = some t) :
    t.account.total = s.account.total.plus w.counts := by
  have hit : s.account.phases[s.phase]? = some (s.account.phases.get ⟨s.phase,ok.1⟩) := by
    simp [ok.1]
  simp only [charge,hit,bind,Option.bind,pure,Option.some.injEq] at eq
  rw [← eq]

theorem splitWalk {es : List Edge} (out : view p true s = some (.inr es))
    (walk : Walk p true s path) :
    ∃ m u r, (m,u) ∈ es ∧ Walk p true u r ∧ path = r.prepend m := by
  cases walk with
  | done h => simp [out] at h
  | more eq hit tail =>
    simp [out] at eq
    subst_vars
    exact ⟨_,_,_,hit,tail,rfl⟩

structure Hop (p : Program) (s t : State) (path r : StackPaths.Path)
    (g : Frame) (fee : Counts) (pick : Option Pick) : Prop where
  stack : t.stack = [g]
  valid : Valid p t
  total : t.account.total = s.account.total.plus fee
  suffix : Walk p true t r
  mark : ∃ e, path = r.prepend ⟨e,pick⟩

def Effect (p : Program) (f g : Frame) (proc : Proc) (bl : Block) (fee : Counts) :=
  ∀ s, ∃ u w, perform p s f [] proc bl (startWork f []) = some (u,w) ∧
    u.stack = [g] ∧ u.account = s.account ∧ u.phase = s.phase ∧ w.counts = fee

theorem advance {fee : Counts} (pc : At p f proc bl) (effect : Effect p f g proc bl fee)
    (stack : s.stack = [f]) (ok : Valid p s) (walk : Walk p true s path) :
    ∃ u r, Hop p s u path r g fee none := by
  obtain ⟨u,w,eq,st,acc,ph,cost⟩ := effect s
  have vu : Valid p u := by simpa only [Valid,acc,ph] using ok
  obtain ⟨t,c,ts,vt⟩ := charged vu w
  have stepOk : step p s = some (w.event,t) := by
    simp [startWork] at eq
    simp [step,stack,pc.1,pc.2,eq,c]
  obtain ⟨m,v,r,hit,tail,endp⟩ := splitWalk (singleton stepOk) walk
  simp only [List.mem_singleton,Prod.mk.injEq] at hit
  obtain ⟨rfl,rfl⟩ := hit
  exact ⟨_,_,ts.trans st,vt,by rw [paid vu c,acc,cost],tail,_,endp⟩

theorem finish {ys : List Cell} {fee : Counts} (pc : At p f proc bl)
    (effect : ∀ s, ∃ w, perform p s f [] proc bl (startWork f []) =
      some ({s with stack := [],answer := some ys},w) ∧ w.counts = fee)
    (stack : s.stack = [f]) (ok : Valid p s) (walk : Walk p true s path) :
    ∃ event, path.events = [⟨event,none⟩] ∧ path.account.total = s.account.total.plus fee := by
  obtain ⟨w,eq,cost⟩ := effect s
  let u : State := {s with stack := [],answer := some ys}
  obtain ⟨t,c,empty,_⟩ := charged (p := p) (s := u) ok w
  have stepOk : step p s = some (w.event,t) := by
    simp [startWork] at eq
    simp [step,stack,pc.1,pc.2,eq,show charge {s with stack := [],answer := some ys} w = some t from c]
  obtain ⟨m,v,r,hit,tail,rfl⟩ := splitWalk (singleton stepOk) walk
  simp only [List.mem_singleton,Prod.mk.injEq] at hit
  obtain ⟨rfl,rfl⟩ := hit
  change v.stack = [] at empty
  cases tail with
  | more h => cases ans : v.answer <;> simp [view,empty,ans] at h
  | done h =>
    cases ans : v.answer <;> simp [view,empty,ans] at h
    subst_vars
    exact ⟨_,rfl,by simpa [StackPaths.Path.prepend,u] using paid (p := p) (s := u) ok c⟩

def menuFee (n k : Nat) (l g r : Bill) : Counts :=
  ⟨1,l.reads+n*g.reads+k*r.reads,1,l.comparisons+n*g.comparisons+k*r.comparisons+(k-1),0⟩

theorem countsEq {a b : Counts} (st : a.steps = b.steps) (rd : a.reads = b.reads)
    (wr : a.writes = b.writes) (cmp : a.comparisons = b.comparisons)
    (ix : a.indexed = b.indexed) : a = b := by
  cases a; cases b; simp_all

private theorem shorter {xs ys : List Nat} (unique : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have mem := sub (List.mem_cons_self (a := i) (l := xs))
    have smaller : xs ⊆ ys.erase i := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact fresh hj
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hj))
    have le := ih rest smaller
    rw [List.length_erase_of_mem mem] at le
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem select {slot n : Nat} {size test score : Term} {fallback : Bool}
    {legal : Nat → Prop} {l guardCost rankCost : Bill}
    (pc : At p f proc bl) (inst : bl.instr = .choose slot size test score fallback)
    (rules : Scan p f slot size test score n legal l guardCost rankCost)
    (live : ∃ i, i < n ∧ legal i)
    (stack : s.stack = [f]) (ok : Valid p s) (walk : Walk p true s path) :
    ∃ a pick u r, a < n ∧ legal a ∧ pick.action = some a ∧
      1 ≤ pick.allowed.length ∧ pick.allowed.length ≤ n ∧
      Hop p s u path r (picked f bl.next slot a)
        (menuFee n pick.allowed.length l guardCost rankCost) (some pick) := by
  obtain ⟨m,w,read,ex,rd,cmp⟩ := inspect rules (startWork f [])
  obtain ⟨a,ha⟩ := live
  have ha' := (ex.1 a).mpr ha
  have best := ex.2.2
  cases winner : m.best with
  | none =>
    rw [winner] at best
    simp [show m.choices = [] from best] at ha'
  | some b =>
    rw [winner] at best
    let xs := m.choices.reverse
    have mem : b.1 ∈ m.choices := best
    have len : 1 ≤ xs.length := List.length_pos_of_mem (List.mem_reverse.mpr mem)
    have bound : xs.length ≤ n := by
      have sub : m.choices ⊆ List.range n := fun i h => List.mem_range.mpr ((ex.1 i).mp h).1
      simpa [xs] using shorter ex.2.1 sub
    let w' := {w with counts := {w.counts with writes := w.counts.writes+1}}
    have fee : w'.counts = menuFee n xs.length l guardCost rankCost := by
      obtain ⟨st,wr,ix⟩ := choices p f slot size test score _ _ _ read
      simp [startWork] at rd cmp st wr ix
      apply countsEq <;> simp [menuFee,xs,w',st,wr,ix,rd,cmp]
    let fn : Nat → Option Edge := fun i => do
      let t ← charge (back s (picked f bl.next slot i) []) w'
      return (⟨w'.event,some ⟨xs,some b.1,some i,false⟩⟩,t)
    let q := fun e : Edge => ∃ i, i < n ∧ legal i ∧
      e.1 = ⟨w'.event,some ⟨xs,some b.1,some i,false⟩⟩ ∧
      e.2.stack = [picked f bl.next slot i] ∧ Valid p e.2 ∧
      e.2.account.total = s.account.total.plus w'.counts
    have each : ∀ i ∈ xs, ∃ e, fn i = some e ∧ q e := by
      intro i hi
      have legalI := (ex.1 i).mp (List.mem_reverse.mp hi)
      let v := back s (picked f bl.next slot i) []
      obtain ⟨t,c,st,vt⟩ := charged (p := p) (s := v) ok w'
      exact ⟨(_,t),by simp only [fn,show charge (back s (picked f bl.next slot i) []) w' = some t from c,
        bind,Option.bind,pure],i,legalI.1,legalI.2,rfl,st,vt,paid (p := p) (s := v) ok c⟩
    obtain ⟨es,edges,_,all⟩ := mapped fn xs q each
    have out : view p true s = some (.inr es) := by
      simp [startWork] at read
      simp [view,stack,pc.1,pc.2,inst,read,winner,guard,mem]
      change ((xs.mapM fn).bind fun e => some (Sum.inr e : Node)) = _
      rw [edges]
      rfl
    obtain ⟨mark,u,r,hit,tail,rfl⟩ := splitWalk out walk
    obtain ⟨i,hi,allowed,eq,st,vt,c⟩ := all _ hit
    change mark = _ at eq
    subst mark
    exact ⟨i,⟨xs,some b.1,some i,false⟩,u,r,hi,allowed,rfl,len,bound,st,vt,by rw [← fee]; exact c,tail,_,rfl⟩

end ORProof.Meter
run_cmd ORProof.audit `ORProof.Meter.paid
run_cmd ORProof.audit `ORProof.Meter.splitWalk
run_cmd ORProof.audit `ORProof.Meter.advance
run_cmd ORProof.audit `ORProof.Meter.finish
run_cmd ORProof.audit `ORProof.Meter.countsEq
run_cmd ORProof.audit `ORProof.Meter.select
