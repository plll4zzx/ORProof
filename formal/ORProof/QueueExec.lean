import ORProof.QueueSource
import ORProof.Policy

/- An executable counterpart to the queue trace relation. No transition
   witness, selected axis, child label, or final state is an input. -/
namespace ORProof.Queue.Exec
open Enclosure Policy

private def pending (s : State) (children : List Region) : List Region :=
  s.queue.eraseIdx (s.focus.getD 0) ++ children

private def offspring (m : Model) (s : State) (i : Nat) : List Region :=
  let b := (s.current.map Region.box).getD []
  let (lo,hi) := b[i]?.getD (0,-1)
  ((Frontier.valuesIn lo hi).map (fun v => b.set i (v,v))).map m.annotate

/-- A proposed event is always checked by step. Invalid reads, negative
    indices and invalid ranks cannot be admitted via the defaults here. -/
def propose (m : Model) (lim : Nat) (s : State) : Op → Event
  | .start _ => .start
  | .test g _ _ => .test ((test s lim g).getD false)
  | .loop g _ r _ _ =>
    .loop ((test s lim g).getD false) ((number s lim r).getD 0).toNat
  | .focus a _ => .focus ((number s lim a).getD 0).toNat
  | .split a _ =>
    let i := ((number s lim a).getD 0).toNat
    let rs := offspring m s i
    .split i rs (pending s rs).length (rank (pending s rs))
  | .exclude _ => .exclude (pending s []).length (rank (pending s []))
  | .visit _ => .visit (pending s []).length (rank (pending s []))
  | .prune _ => .prune (pending s []).length (rank (pending s []))
  | .pause => .pause
  | .finish => .finish

variable {m : Model} {lim : Nat} {s t : State} {op : Op} {e : Event}

theorem labels (m : Model) (lim : Nat) (s : State) (op : Op) :
    ∀ r ∈ added (propose m lim s op), r = m.annotate r.box := by
  cases op <;> simp only [propose,added,List.not_mem_nil,false_implies,implies_true]
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  rfl

private theorem bindOk {α β : Type} {a : Option α} {f : α → Option β} {b : β} :
    a.bind f = some b ↔ ∃ x, a = some x ∧ f x = some b := by cases a <;> simp
private theorem guardOk {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by cases x; by_cases h : p <;> simp [guard,h]

private theorem shape {rs : List Region} {k w n : Nat} (h : replace s rs k w n = some t) :
    (pending s rs).length = k ∧ rank (pending s rs) = w := by
  simp [replace, bindOk, guardOk] at h
  obtain ⟨i,hi,_,⟨⟨sz,mass⟩,_⟩,_⟩ := h
  simp [pending,hi,sz,mass]

/- Every step with correct model annotations can be reconstructed. -/
set_option maxHeartbeats 1200000 in
theorem reconstruct (a : ∀ r ∈ added e, r = m.annotate r.box)
    (h : step lim s op e = some t) : propose m lim s op = e := by
  unfold step at h
  split at h <;> try contradiction
  all_goals try rfl
  all_goals simp [bindOk,guardOk] at h
  · rcases h with ⟨hg,rfl,_⟩ | ⟨hg,rfl,_⟩ <;> simp [propose,hg]
  · rcases h with ⟨_,(⟨hg,rfl,_,hr,⟨_,rfl⟩,_⟩ | ⟨hg,rfl,_,hr,⟨_,rfl⟩,_⟩)⟩ <;>
      simp [propose,hg,hr]
  · obtain ⟨_,ha,⟨eq,_⟩,_⟩ := h
    simp [propose,ha,eq]
  · rename_i axis n i kids k w
    obtain ⟨parent,focus,_,x,hx,lo,hi,get,_,boxes,left⟩ := h
    have rebuilt : offspring m s i = kids := by
      have eq : kids = (kids.map Region.box).map m.annotate := by
        rw [List.map_map]
        conv => lhs; rw [← List.map_id kids]
        exact List.map_congr_left a
      rw [boxes] at eq
      simpa [offspring,focus,get] using eq.symm
    simp [propose,x,hx,rebuilt,(shape left).1,(shape left).2]
  · obtain ⟨_,_,_,left⟩ := h
    simp [propose,(shape left).1,(shape left).2]
  · obtain ⟨_,_,_,left⟩ := h
    simp [propose,(shape left).1,(shape left).2]
  · obtain ⟨_,_,_,_,left,_⟩ := h
    simp [propose,(shape left).1,(shape left).2]

def tick (m : Model) (code : List Op) (lim : Nat) (s : State) : Option (Event × State) := do
  guard (s.stopped.isNone && s.used < lim)
  let op ← code[s.pc]?
  let charged := {s with used := s.used+1}
  let e := propose m lim charged op
  let t ← step lim charged op e
  guard (t.used == s.used+1)
  return (e,t)

/-- Fuel limits execution independently of the program-visible step budget.
    An unfinished prefix never yields an answer. -/
def drive (m : Model) (code : List Op) (lim : Nat) : Nat → State → Option (Trace × State)
  | 0, s => if s.stopped.isSome then some ([],s) else none
  | fuel+1, s => do
    if s.stopped.isSome then return ([],s)
    let (e,u) ← tick m code lim s
    let (es,t) ← drive m code lim fuel u
    return ((s.pc,e)::es,t)

variable {code : List Op} {fuel pc : Nat} {es : Trace}

private theorem splitRun :
    run code lim s ((pc,e)::es) = some t ↔
      s.stopped = none ∧ s.pc = pc ∧ s.used < lim ∧
      ∃ op u, code[pc]? = some op ∧ step lim {s with used := s.used+1} op e = some u ∧
        u.used = s.used+1 ∧ run code lim u es = some t := by
  rw [run]
  cases a : code[pc]? with
  | none => simp
  | some op =>
    cases b : step lim {s with used := s.used+1} op e with
    | none => simp [b]
    | some u => simp [b,and_assoc]

private theorem tickSpec :
    tick m code lim s = some (e,t) ↔
      s.stopped = none ∧ s.used < lim ∧ (∀ r ∈ added e, r = m.annotate r.box) ∧
      ∃ op, code[s.pc]? = some op ∧ step lim {s with used := s.used+1} op e = some t ∧
        t.used = s.used+1 := by
  simp [tick,bindOk,guardOk]
  constructor
  · rintro ⟨⟨openS,room⟩,op,lookup,u,h,charge,rfl,rfl⟩
    exact ⟨openS,room,labels _ _ _ _,op,lookup,h,charge⟩
  · rintro ⟨openS,room,a,op,lookup,h,charge⟩
    exact ⟨⟨openS,room⟩,op,lookup,t,by rw [reconstruct a h]; exact h,charge,reconstruct a h,rfl⟩

private theorem splitLabels : Exact m ((pc,e)::es) ↔
    (∀ r ∈ added e, r = m.annotate r.box) ∧ Exact m es := by
  simp only [Exact,introduced,List.flatMap_cons,List.forall_mem_append]

/-- Equality includes every event and its program counter, the entire
    ordered frontier, the incumbent, and both stopping modes. -/
theorem drive_iff :
    drive m code lim fuel s = some (es,t) ↔
      Exact m es ∧ run code lim s es = some t ∧ t.stopped ≠ none ∧ es.length ≤ fuel := by
  induction fuel generalizing s es with
  | zero =>
    cases es with
    | nil => cases h : s.stopped <;> simp [drive,Exact,introduced,run,h] <;> rintro rfl <;> simp [h]
    | cons => simp [drive]
  | succ fuel ih =>
    cases es with
    | nil =>
      cases h : s.stopped <;> simp [drive,Exact,introduced,run,h,bindOk] <;> rintro rfl <;> simp [h]
    | cons event es =>
      obtain ⟨pc,e⟩ := event
      rw [splitRun,splitLabels]
      cases h : s.stopped with
      | some => simp [drive,h]
      | none =>
        simp [drive,h,bindOk]
        constructor
        · rintro ⟨_,u,one,tail,rfl,rfl⟩
          obtain ⟨_,room,first,op,lookup,stepOk,charge⟩ := tickSpec.mp one
          obtain ⟨rest,ran,stop,len⟩ := ih.mp tail
          rw [h] at stepOk
          exact ⟨⟨first,rest⟩,⟨rfl,room,op,lookup,u,stepOk,charge,ran⟩,stop,len⟩
        · rintro ⟨⟨first,rest⟩,⟨rfl,room,op,lookup,u,stepOk,charge,ran⟩,stop,len⟩
          exact ⟨e,u,tickSpec.mpr ⟨h,room,first,op,lookup,by rw [h]; exact stepOk,charge⟩,
            ih.mpr ⟨rest,ran,stop,len⟩,rfl,rfl⟩

/-- No visible time remains in decision mode. The evaluation result,
    including failure of a read without a focus, is clock-independent. -/
theorem noClockNumber (s : State) (a b : Nat) (n : Num) :
    number s a (QueueSource.noLimit n) = number s b (QueueSource.noLimit n) := by
  induction n <;> simp_all [QueueSource.noLimit,number]

theorem noClockTest (s : State) (a b : Nat) (g : Guard) :
    test s a (QueueSource.unbounded g) = test s b (QueueSource.unbounded g) := by
  induction g <;> simp_all [QueueSource.unbounded,test,noClockNumber s a b] <;> rfl

theorem noClockStep (s : State) (a b : Nat) (op : Op) (e : Event) :
    step a s (QueueSource.decision op) e = step b s (QueueSource.decision op) e := by
  cases op <;> cases e <;> simp only [QueueSource.decision,step,noClockNumber s a b,noClockTest s a b]
  all_goals rfl

theorem setClock {high : Nat} (le : s.used + es.length ≤ high)
    (ran : run (code.map QueueSource.decision) lim s es = some t) :
    run (code.map QueueSource.decision) high s es = some t := by
  induction es generalizing s with
  | nil => exact ran
  | cons row es ih =>
    obtain ⟨pc,e⟩ := row
    obtain ⟨openS,whereAt,room,op,u,lookup,one,charge,rest⟩ := splitRun.mp ran
    rw [List.getElem?_map] at lookup
    cases get : code[pc]? with
    | none => simp [get] at lookup
    | some raw =>
      simp [get] at lookup
      subst op
      rw [noClockStep _ lim high] at one
      simp only [List.length_cons] at le
      exact splitRun.mpr ⟨openS,whereAt,by omega,_,u,
        by rw [List.getElem?_map,get]; rfl,one,charge,ih (by omega) rest⟩

/-- A decision program may not suspend. The clock is only a resource for
    the evaluator. There is no trace parameter. -/
def execute (code : List Op) (m : Model) (seed : Box) (clock : Nat) :
    Option (Trace × State) := do
  let (log,last) ← drive m code clock clock (initial (m.annotate seed) 0)
  guard (last.stopped == some false)
  return (log,last)

def fromText (text : String) (m : Model) (seed : Box) (clock : Nat) : Option (Trace × State) := do
  execute (← QueueSource.interpret text) m seed clock

variable {seed : Box} {text : String}

theorem execute_iff :
    execute code m seed lim = some (es,t) ↔
    Exact m es ∧ run code lim (initial (m.annotate seed) 0) es = some t ∧ t.stopped = some false := by
  simp [execute,bindOk,guardOk]
  constructor
  · rintro ⟨a,u,h,stop,rfl,rfl⟩
    have ok := drive_iff.mp h
    exact ⟨ok.1,ok.2.1,stop⟩
  · rintro ⟨labels,ran,stop⟩
    obtain ⟨clockEq,room⟩ := Queue.clock (by simp [initial]) ran
    simp [initial] at clockEq
    exact ⟨es,t,drive_iff.mpr ⟨labels,ran,by simp [stop],clockEq ▸ room⟩,stop,rfl,rfl⟩

theorem retime {high : Nat} (le : es.length ≤ high) (done : fromText text m seed lim = some (es,t)) :
    fromText text m seed high = some (es,t) := by
  unfold fromText QueueSource.interpret at *
  cases h : QueueSource.read text <;> simp [h] at done ⊢
  obtain ⟨labels,ran,stop⟩ := execute_iff.mp done
  exact execute_iff.mpr ⟨labels,setClock (by simpa [initial]) ran,stop⟩

private theorem fromText_length (done : fromText text m seed lim = some (es,t)) :
    es.length ≤ lim := by
  cases h : QueueSource.interpret text <;> simp [fromText,h] at done
  obtain ⟨a,b⟩ := Queue.clock (by simp [initial]) (execute_iff.mp done).2.1
  simp [initial] at a
  omega

/-- The exact cut-off is the number of steps of the successful run.
    No smaller clock can produce a different, shorter solution. -/
theorem clockResult (done : fromText text m seed lim = some (es,t)) (k : Nat) :
    fromText text m seed k = if es.length ≤ k then some (es,t) else none := by
  split
  · exact retime (by assumption) done
  · next short =>
    cases h : fromText text m seed k with
    | none => rfl
    | some pair =>
      obtain ⟨fs,u⟩ := pair
      have enough := fromText_length done
      have fits := fromText_length h
      have again := retime (high := lim) (by omega) h
      rw [done] at again
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj again)
      omega

end ORProof.Queue.Exec
