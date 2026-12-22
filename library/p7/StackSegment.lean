import ORProof.StackMachine

/- Deterministic fragments of the typed machine. The caller stack and valid
   accounting phase are preserved across the fragment. -/
namespace ORProof.Segment
open StackMachine

def Valid (p : Program) (s : State) : Prop :=
  s.phase < s.account.phases.length ∧ p.procs.length = s.account.calls.length

def Path (p : Program) (f g : Frame) (sites : List (Nat × Nat)) : Prop :=
  ∀ s rest, s.stack = f :: rest → Valid p s →
    ∃ t es, Runs p s es t ∧ t.stack = g :: rest ∧ Valid p t ∧
      es.map (fun e => (e.proc,e.pc)) = sites

variable {p : Program} {f g h : Frame} {xs ys : List (Nat × Nat)}

theorem Path.nil : Path p f f [] :=
  fun s _ stack valid => ⟨s,[],.nil _,stack,valid,rfl⟩

theorem append {s t u : State} {as bs : List Event}
    (left : Runs p s as t) (right : Runs p t bs u) : Runs p s (as ++ bs) u := by
  induction left with
  | nil => exact right
  | cons edge _ ih => exact .cons edge (ih right)

theorem Path.thenDo (l : Path p f g xs) (r : Path p g h ys) : Path p f h (xs ++ ys) := by
  intro s rest stack ok
  obtain ⟨t,a,ra,ts,tv,ae⟩ := l s rest stack ok
  obtain ⟨u,b,rb,us,uv,be⟩ := r t rest ts tv
  exact ⟨u,a++b,append ra rb,us,uv,by rw [List.map_append,ae,be]⟩

theorem charged {s : State} (ok : Valid p s) (w : Work) :
    ∃ t, charge s w = some t ∧ t.stack = s.stack ∧ Valid p t := by
  have hit : s.account.phases[s.phase]? = some (s.account.phases.get ⟨s.phase, ok.1⟩) := by
    simp [show s.phase < s.account.phases.length from ok.1]
  simp only [charge, hit, bind, Option.bind, pure]
  exact ⟨_,rfl,rfl,by simpa [Valid] using ok⟩

def startWork (f : Frame) (rest : List Frame) : Work :=
  {event := {proc := f.proc, pc := f.pc, depth := (f :: rest).length}}

def At (p : Program) (f : Frame) (proc : Proc) (b : Block) : Prop :=
  p.procs[f.proc]? = some proc ∧ proc.blocks[f.pc]? = some b

variable {proc : Proc} {bl : Block}

theorem single (atPC : At p f proc bl)
    (ok : ∀ s rest, ∃ w, perform p s f rest proc bl (startWork f rest) = some (back s g rest,w)
      ∧ w.event.proc = f.proc ∧ w.event.pc = f.pc) :
    Path p f g [(f.proc,f.pc)] := by
  intro s rest stack valid
  obtain ⟨w,edge,pr,pc⟩ := ok s rest
  obtain ⟨t,c,ts,tv⟩ := charged (p := p) (s := back s g rest) valid w
  refine ⟨t,[w.event],.cons ?_ (.nil _),ts,tv,by simp [pr,pc]⟩
  simp only [startWork,List.length_cons] at edge
  simp [step,stack,atPC.1,atPC.2,edge,c]

/-- The observation list and counters may grow, but evaluation may not change
    the originating instruction. -/
def Keeps (a b : Work) := b.event.proc = a.event.proc ∧ b.event.pc = a.event.pc

theorem Keeps.trans {a b c : Work} (u : Keeps a b) (v : Keeps b c) : Keeps a c :=
  ⟨v.1.trans u.1, v.2.trans u.2⟩

def Yields (p : Program) (f : Frame) (t : Term) (x : Int) : Prop :=
  ∀ a, ∃ b, value p f t a = some (x,b) ∧ Keeps a b

theorem literal (x : Int) : Yields p f (.num x) x :=
  fun a => ⟨a,rfl,rfl,rfl⟩

theorem localRead {s : Nat} {x : Int} (h : f.locals[s]? = some (some [x])) :
    Yields p f (.load (.slot s)) x := by
  intro a
  simp [value, evalTerm, readCell, modifyCounts, modify, bind, StateT.bind, requireSome, h]
  exact ⟨_,rfl,rfl,rfl⟩

theorem indexed {t : Term} {j s : Nat} {v : Cell} {x : Int}
    (pos : Yields p f t (↑j)) (cell : f.locals[s]? = some (some v)) (item : v[j]? = some x) :
    Yields p f (.index (.slot s) t) x := by
  intro a
  obtain ⟨b,h,k⟩ := pos a
  unfold value at h
  simp [value, evalTerm, readCell, modifyCounts, modify, bind, StateT.bind, requireSome, h,
    guard, cell, item, pure, StateT.pure]
  change ∃ d, v[j]?.map (fun z => (z, {b with counts := {b.counts with reads := b.counts.reads+1}})) = some (x,d) ∧ Keeps a d
  rw [item]
  exact ⟨_,rfl,k.1,k.2⟩

theorem observed {t : Term} {j s : Nat} {v : Cell} {x : Int}
    (pos : Yields p f t (↑j)) (cell : p.inputs[s]? = some v) (item : v[j]? = some x) :
    Yields p f (.index (.input s) t) x := by
  intro a
  obtain ⟨b,h,k⟩ := pos a
  unfold value at h
  simp [value, evalTerm, readCell, modifyCounts, modify, bind, StateT.bind, requireSome, h,
    guard, cell, item, pure, StateT.pure, changeEvent]
  change ∃ d, v[j]?.map (fun z => (z, {b with
      counts := {b.counts with reads := b.counts.reads+1}
      event := {b.event with observations := b.event.observations ++ [(s,some j)]}})) = some (x,d) ∧ Keeps a d
  rw [item]
  exact ⟨_,rfl,k.1,k.2⟩

theorem binaryOp {l r : Term} {x y : Int} (left : Yields p f l x) (right : Yields p f r y)
    (op : Op) (eager : op ≠ .both ∧ op ≠ .either := by simp) :
    Yields p f (.bin op l r) (binary op x y) := by
  intro a
  obtain ⟨b,h,k⟩ := left a
  cases op <;> try solve | simp at eager
  all_goals
    unfold value at h
    simp only [value, evalTerm, bind, StateT.bind, h, Option.bind, pure, StateT.pure]
    first
    | obtain ⟨c,e,u⟩ := right b
      unfold value at e
      rw [e]
      exact ⟨c,rfl,k.trans u⟩
    | let b' := {b with counts := {b.counts with comparisons := b.counts.comparisons+1}}
      obtain ⟨c,e,u⟩ := right b'
      have eq : (modifyCounts (fun v => {v with comparisons := v.comparisons+1})) b =
          some ((), b') := rfl
      unfold value at e
      rw [eq]
      simp only [Option.bind,e]
      exact ⟨c,rfl,k.trans u⟩

theorem branch {test : Term} {x : Int} (atPC : At p f proc bl)
    (inst : bl.instr = .branch test) (check : Yields p f test x) :
    Path p f {f with pc := if x != 0 then bl.next else bl.alt} [(f.proc,f.pc)] := by
  apply single atPC
  intro s rest
  obtain ⟨a,e,k⟩ := check (startWork f rest)
  simp only [perform,inst,bind,StateT.bind,e,Option.bind]
  exact ⟨_,rfl,k.1,k.2⟩

theorem temp {l r : Term} {op : Op} {x : Int} {j : Nat}
    (atPC : At p f proc bl) (inst : bl.instr = .init j false none (.bin op l r))
    (rhs : Yields p f (.bin op l r) x) (room : j < f.locals.length) :
    Path p f {f with pc := bl.next, locals := f.locals.set j (some [x])} [(f.proc,f.pc)] := by
  apply single atPC
  intro s rest
  obtain ⟨a,e,k⟩ := rhs (startWork f rest)
  simp [perform,inst,cell,bind,StateT.bind,e,Option.bind,put,room,guard,pure,StateT.pure]
  exact ⟨_,rfl,k.1,k.2⟩

/-- Lift a stack-changing instruction with its actual program counter. -/
theorem transition {s u : State} {rest : List Frame} {w : Work}
    (pc : At p f proc bl) (stack : s.stack = f :: rest) (ok : Valid p u)
    (effect : perform p s f rest proc bl (startWork f rest) = some (u,w)) :
    ∃ t, step p s = some (w.event,t) ∧ t.stack = u.stack ∧ Valid p t := by
  obtain ⟨t,h,ts,v⟩ := charged ok w
  refine ⟨t,?_,ts,v⟩
  simp only [startWork,List.length_cons] at effect
  simp [step,stack,pc.1,pc.2,effect,h]

theorem assign {j : Nat} {rhs : Term} {x : Int} (atPC : At p f proc bl)
    (inst : bl.instr = .update [⟨j,none,rhs⟩]) (v : Yields p f rhs x)
    {old : Int} (slot : f.locals[j]? = some (some [old])) :
    Path p f {f with pc := bl.next, locals := f.locals.set j (some [x])} [(f.proc,f.pc)] := by
  have room := (List.getElem?_eq_some_iff.mp slot).choose
  apply single atPC
  intro s rest
  obtain ⟨a,e,k⟩ := v (startWork f rest)
  simp [perform,inst,List.mapM_cons,prepare,Option.mapM,bind,StateT.bind,e,
    Option.bind,commit,requireSome,slot,put,room,guard,pure,StateT.pure]
  exact ⟨_,rfl,k.1,k.2⟩

theorem validateAll (inv : List Term) (holds : ∀ x ∈ inv, Yields p f x 1) (a : Work) :
    ∃ b, validate p f inv none a = some ((),b) ∧ Keeps a b := by
  induction inv generalizing a with
  | nil => exact ⟨a,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨b,ex,k⟩ := holds x (by simp) a
    obtain ⟨d,ed,kd⟩ := ih (fun t ht => holds t (by simp [ht])) b
    unfold value at ex
    refine ⟨d,?_,k.trans kd⟩
    unfold validate at *
    simp [List.forM_cons,bind,StateT.bind,ex,guard,pure,StateT.pure]
    simpa [bind,StateT.bind,guard,pure,StateT.pure] using ed

def setRank (f : Frame) (r : Int) (take : Bool) (bl : Block) : Frame :=
  let outside := f.loops.filter (fun x => x.1 != f.pc)
  {f with loops := if take then (f.pc,r)::outside else outside, pc := if take then bl.next else bl.alt}

/-- The machine checks the invariant even on exit and the rank even on a
    zero-trip loop. Only entering the body installs a new rank. -/
theorem loopTest {test measure : Term} {inv : List Term} {r : Int} {take : Bool}
    (atPC : At p f proc bl) (inst : bl.instr = .loop test inv measure)
    (holds : ∀ x ∈ inv, Yields p f x 1) (rank : Yields p f measure r)
    (guarded : Yields p f test (bit take)) (lo : 0 ≤ r)
    (drops : ∀ old, f.loops.lookup f.pc = some old → r < old) :
    Path p f (setRank f r take bl) [(f.proc,f.pc)] := by
  apply single atPC
  intro s rest
  obtain ⟨a,valid,ka⟩ := validateAll inv holds (startWork f rest)
  obtain ⟨b,eb,kb⟩ := rank a
  obtain ⟨d,ed,kd⟩ := guarded b
  have kept := (ka.trans kb).trans kd
  cases past : f.loops.lookup f.pc with
  | none =>
    cases take <;> simp [perform,inst,bind,StateT.bind,valid,eb,past,guard,lo,ed,pure,StateT.pure] <;>
      exact ⟨_,rfl,kept.1,kept.2⟩
  | some old =>
    have lt := drops old past
    cases take <;> simp [perform,inst,bind,StateT.bind,valid,eb,past,guard,lo,lt,ed,pure,StateT.pure] <;>
      exact ⟨_,rfl,kept.1,kept.2⟩

theorem inputRead {s : Nat} {x : Int} (h : p.inputs[s]? = some [x]) :
    Yields p f (.load (.input s)) x := by
  intro a
  simp [value,evalTerm,readCell,changeEvent,modifyCounts,modify,bind,StateT.bind,requireSome,h]
  exact ⟨_,rfl,rfl,rfl⟩

theorem zero {j : Nat} (atPC : At p f proc bl)
    (inst : bl.instr = .init j false none (.num 0)) (room : j < f.locals.length) :
    Path p f {f with pc := bl.next, locals := f.locals.set j (some [0])} [(f.proc,f.pc)] := by
  apply single atPC
  intro s rest
  simp [perform,inst,cell,value,evalTerm,bind,StateT.bind,Option.bind,put,room,guard,pure,StateT.pure]
  exact ⟨_,rfl,rfl,rfl⟩

theorem lookupOutside {loops : List (Nat × Int)} {q k : Nat} (diff : k ≠ q) :
    (loops.filter (fun x => x.1 != q)).lookup k = loops.lookup k := by
  induction loops with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,r⟩ := a
    by_cases eq : i = q
    · subst i; simp [List.lookup,beq_eq_false_iff_ne.mpr diff,ih]
    · by_cases hit : k = i
      · subst i; simp [List.lookup,eq]
      · simp [List.lookup,hit,Ne.symm hit,eq,ih]

theorem lookupCleared (loops : List (Nat × Int)) (q : Nat) :
    (loops.filter (fun x => x.1 != q)).lookup q = none := by
  induction loops with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,r⟩ := a
    by_cases eq : i = q
    · subst i; simp [ih]
    · simp [List.lookup,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq),ih]

def filled (f : Frame) (pc j n : Nat) (x : Int) : Frame :=
  {f with
    pc
    locals := f.locals.set j (some (List.replicate n x))
    sizes := (j,n) :: f.sizes.filter (fun z => z.1 != j)}

theorem fill {j n : Nat} {size rhs : Term} {x : Int}
    (atPC : At p f proc bl) (inst : bl.instr = .init j true (some size) rhs)
    (length : Yields p f size (↑n)) (item : Yields p f rhs x) (room : j < f.locals.length) :
    Path p f (filled f bl.next j n x) [(f.proc,f.pc)] := by
  intro s rest stack valid
  obtain ⟨a,ea,ka⟩ := length (startWork f rest)
  obtain ⟨b,eb,kb⟩ := item a
  let t := back {s with cells := s.cells-(f.sizes.lookup j).getD 0+n} (filled f bl.next j n x) rest
  let w := {b with counts := {b.counts with writes := b.counts.writes+n}}
  have effect : perform p s f rest proc bl (startWork f rest) = some (t,w) := by
    simp [perform,inst,bind,StateT.bind,ea,eb,Option.bind,put,room,guard,pure,StateT.pure]
    rfl
  obtain ⟨u,edge,us,uv⟩ := transition atPC stack (show Valid p t from valid) effect
  have kept := ka.trans kb
  exact ⟨u,[w.event],.cons edge (.nil _),us,uv,by simp [w,kept.1,kept.2,startWork]⟩

end ORProof.Segment

run_cmd ORProof.audit `ORProof.Segment.Path.nil
run_cmd ORProof.audit `ORProof.Segment.append
run_cmd ORProof.audit `ORProof.Segment.Path.thenDo
run_cmd ORProof.audit `ORProof.Segment.charged
run_cmd ORProof.audit `ORProof.Segment.single
run_cmd ORProof.audit `ORProof.Segment.Keeps.trans
run_cmd ORProof.audit `ORProof.Segment.literal
run_cmd ORProof.audit `ORProof.Segment.localRead
run_cmd ORProof.audit `ORProof.Segment.indexed
run_cmd ORProof.audit `ORProof.Segment.observed
run_cmd ORProof.audit `ORProof.Segment.binaryOp
run_cmd ORProof.audit `ORProof.Segment.branch
run_cmd ORProof.audit `ORProof.Segment.temp
run_cmd ORProof.audit `ORProof.Segment.transition
run_cmd ORProof.audit `ORProof.Segment.assign
run_cmd ORProof.audit `ORProof.Segment.loopTest
run_cmd ORProof.audit `ORProof.Segment.inputRead
run_cmd ORProof.audit `ORProof.Segment.zero
run_cmd ORProof.audit `ORProof.Segment.lookupOutside
run_cmd ORProof.audit `ORProof.Segment.lookupCleared
run_cmd ORProof.audit `ORProof.Segment.fill
run_cmd ORProof.audit `ORProof.Segment.validateAll
