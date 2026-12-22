namespace ORProof.AllActions
open StackMachine StackPaths Segment

/-- The continuation is independent of the incoming counters. -/
def From (p : Program) (f : Frame) (post : List Cell → Prop) :=
  ∀ s, s.stack = [f] → Valid p s → Total p s post

variable {p : Program} {f g : Frame} {post : List Cell → Prop}

theorem via {sites : List (Nat × Nat)} (path : Segment.Path p f g sites)
    (tail : From p g post) : From p f post := by
  intro s stack ok
  obtain ⟨t,es,run,st,vt,_⟩ := path s [] stack ok
  exact segment run (tail t st vt)

theorem returned {s : State} {ys : List Cell} (empty : s.stack = [])
    (ans : s.answer = some ys) (good : post ys) : Total p s post :=
  done (r := ⟨[],ys,s.account⟩) (by simp [view,empty,ans]) good

theorem finish {proc : Proc} {bl : Block} {ys : List Cell}
    (pc : At p f proc bl)
    (effect : ∀ s, ∃ w, perform p s f [] proc bl (startWork f []) =
      some ({s with stack := [], answer := some ys},w))
    (spec : post ys) : From p f post := by
  intro s stack ok
  obtain ⟨w,h⟩ := effect s
  let u : State := {s with stack := [], answer := some ys}
  obtain ⟨t,c,empty,_⟩ := charged (p := p) (s := u) ok w
  have edge : step p s = some (w.event,t) := by
    simp [startWork] at h
    simp [step,stack,pc.1,pc.2,h,show charge {s with stack := [], answer := some ys} w = some t from c]
  apply advance edge
  apply returned empty _ spec
  have hit : u.account.phases[u.phase]? = some (u.account.phases.get ⟨u.phase,ok.1⟩) := by
    simp [show u.phase < u.account.phases.length from ok.1]
  simp only [charge,hit,bind,Option.bind,pure,Option.some.injEq] at c
  rw [← c]

theorem mapped {α β : Type} (fn : α → Option β) (xs : List α) (q : β → Prop)
    (ok : ∀ x ∈ xs, ∃ y, fn x = some y ∧ q y) :
    ∃ ys, xs.mapM fn = some ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, q y := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,eq,pass⟩ := ok x (by simp)
    obtain ⟨ys,tail,len,all⟩ := ih fun z hit => ok z (List.mem_cons_of_mem _ hit)
    refine ⟨y::ys,by simp [List.mapM_cons,eq,tail],by simp [len],?_⟩
    intro z hit
    rcases List.mem_cons.mp hit with rfl|h
    · exact pass
    · exact all _ h

def picked (f : Frame) (pc slot a : Nat) :=
  {f with pc, locals := f.locals.set slot (some [↑a])}

theorem choose {proc : Proc} {bl : Block} {slot : Nat} {size test score : Term}
    {fallback : Bool} (allowed : Nat → Prop)
    (pc : At p f proc bl) (inst : bl.instr = .choose slot size test score fallback)
    (choices : ∃ m w best cost, menu p f slot size test score (startWork f []) = some (m,w) ∧
      m.best = some (best,cost) ∧ allowed best ∧ (∀ a, a ∈ m.choices ↔ allowed a))
    (tail : ∀ a, allowed a → From p (picked f bl.next slot a) post) :
    From p f post := by
  intro s stack ok
  obtain ⟨m,w,best,cost,read,preferred,legal,domain⟩ := choices
  let xs := m.choices.reverse
  have hit : best ∈ xs := List.mem_reverse.mpr ((domain best).mpr legal)
  let u := {w with counts := {w.counts with writes := w.counts.writes+1}}
  let fn : Nat → Option Edge := fun a => do
    let t ← charge (back s (picked f bl.next slot a) []) u
    return (⟨u.event,some ⟨xs,some best,some a,false⟩⟩,t)
  have each : ∀ a ∈ xs, ∃ e, fn a = some e ∧ Total p e.2 post := by
    intro a ha
    obtain ⟨t,c,st,vt⟩ := charged (p := p) (s := back s (picked f bl.next slot a) []) ok u
    exact ⟨(_,t),by simp only [fn,c,bind,Option.bind,pure]; rfl,
      tail a ((domain a).mp (List.mem_reverse.mp ha)) t st vt⟩
  obtain ⟨es,edges,len,all⟩ := mapped fn xs (fun e => Total p e.2 post) each
  have live : es ≠ [] := by
    have := List.length_pos_of_mem hit
    intro h; simp [h] at len; omega
  apply fork _ live all
  simp [startWork] at read
  simp [view,stack,pc.1,pc.2,inst,read,preferred,guard,(domain best).mpr legal]
  change ((xs.mapM fn).bind fun e => some (Sum.inr e : Node)) = _
  rw [edges]
  rfl

/-- A deterministic prefix and suffix can surround an arbitrary action
    at each iteration. Reuse an existing abstract proof for every choice. -/
theorem simulateAll {S R : Type} {m : Loop.Machine S Nat R} {good : R → Prop}
    (head : S → Frame → Prop)
    (live : ∀ x u, head x u → m.safe x → m.guard x →
      (∀ a, m.allowed x a → ∀ g, head (m.step x a) g → From p g post) → From p u post)
    (exit : ∀ x u, head x u → m.safe x → ¬m.guard x → good (m.answer x) → From p u post)
    {x : S} {k : Nat} (within : Loop.Within m good k x) (init : head x f) : From p f post := by
  induction k generalizing x f with
  | zero => exact False.elim within
  | succ k ih =>
    rw [Loop.Within] at within
    by_cases h : m.guard x
    · exact live x f init within.1 h fun a ha _ next => ih ((within.2.1 h).2 a ha) next
    · exact exit x f init within.1 h (within.2.2 h)

end ORProof.AllActions

run_cmd ORProof.audit `ORProof.AllActions.via
run_cmd ORProof.audit `ORProof.AllActions.returned
run_cmd ORProof.audit `ORProof.AllActions.finish
run_cmd ORProof.audit `ORProof.AllActions.mapped
run_cmd ORProof.audit `ORProof.AllActions.choose
run_cmd ORProof.audit `ORProof.AllActions.simulateAll
