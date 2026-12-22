import ORProof.StackRefinement
import ORProof.Audit

/- A deterministic run can stop at the next choice. At that choice the
   continuation must be proved for every edge, including nonpreferred ones. -/
namespace ORProof.AllActions
open StackMachine StackPaths

def Total (p : Program) (s : State) (post : List Cell → Prop) : Prop :=
  (∃ n, Closed p true n s) ∧ ∀ r, Walk p true s r → post r.answer

variable {p : Program} {s t : State} {post : List Cell → Prop}

theorem witness (ok : Total p s post) : ∃ r, Walk p true s r ∧ post r.answer := by
  have live : ∀ {n s}, Closed p true n s → ∃ r, Walk p true s r := by
    intro n u h
    induction h with
    | done h => exact ⟨_,.done h⟩
    | @more _ es _ h ne _ ih =>
      obtain ⟨⟨m,v⟩,hit⟩ := List.exists_mem_of_ne_nil es ne
      obtain ⟨r,rest⟩ := ih (m,v) hit
      exact ⟨_,.more h hit rest⟩
  obtain ⟨_,tree⟩ := ok.1
  obtain ⟨r,path⟩ := live tree
  exact ⟨r,path,ok.2 r path⟩

theorem done {r : Path} (last : view p true s = some (.inl r))
    (good : post r.answer) : Total p s post := by
  refine ⟨⟨1,.done last⟩,?_⟩
  intro x path
  cases path with
  | done eq => simp [last] at eq; exact eq ▸ good
  | more eq => simp [last] at eq

theorem fork {es : List Edge} (out : view p true s = some (.inr es)) (live : es ≠ [])
    (next : ∀ e ∈ es, Total p e.2 post) : Total p s post := by
  obtain ⟨n,hs⟩ := StackRefinement.uniform (fun e h => (next e h).1)
  refine ⟨⟨n+1,.more out live hs⟩,?_⟩
  intro x path
  cases path with
  | done eq => simp [out] at eq
  | more eq hit rest =>
    simp [out] at eq
    subst_vars
    have pass := (next _ hit).2 _ rest
    exact pass

/-- This implication fails for a selected action alone. StackMachine.step
    refuses choose instructions, so every successful step lifts. -/
theorem singleton {event : Event} (edge : step p s = some (event,t)) :
    view p true s = some (.inr [(⟨event,none⟩,t)]) := by
  cases st : s.stack with
  | nil => simp [step,st] at edge
  | cons f rest =>
    cases pr : p.procs[f.proc]? with
    | none => simp [step,st,pr] at edge
    | some proc =>
      cases pc : proc.blocks[f.pc]? with
      | none => simp [step,st,pr,pc] at edge
      | some bl =>
        cases ins : bl.instr with
        | choose => simp [step,st,pr,pc,perform,ins,failure,StateT.failure] at edge
        | _ => simp [view,st,pr,pc,ins,edge]

theorem advance {event : Event} (edge : step p s = some (event,t))
    (next : Total p t post) : Total p s post := by
  apply fork (singleton edge) (by simp)
  simpa using next

theorem segment {events : List Event} (steps : Runs p s events t)
    (next : Total p t post) : Total p s post := by
  induction steps with
  | nil => exact next
  | cons edge _ ih => exact advance edge (ih next)

theorem report {r : Report} (init : start p = some s)
    (ok : check p r = true) (good : post r.answer) : Total p s post := by
  obtain ⟨u,v,begun,steps,empty,ans,_⟩ := (StackMachine.exact p r).mp ok
  rw [init] at begun
  cases begun
  apply segment steps
  exact done (r := ⟨[],r.answer,v.account⟩) (by simp [view,empty,ans]) good

/-- One observation of the actual tree, followed by any deterministic
    fragment per successor. Branches may have different lengths and ranks. -/
theorem ranked {α : Type} (inv : α → State → Prop) (rank : α → Nat)
    (progress : ∀ a u, inv a u →
      (∃ r, view p true u = some (.inl r) ∧ post r.answer) ∨
      ∃ es, view p true u = some (.inr es) ∧ es ≠ [] ∧
        ∀ e ∈ es, ∃ v events, Runs p e.2 events v ∧
          (Total p v post ∨ ∃ b, inv b v ∧ rank b < rank a))
    {a : α} (init : inv a s) : Total p s post := by
  generalize eq : rank a = n
  induction n using Nat.strongRecOn generalizing a s with
  | ind n ih =>
    rcases progress a s init with exit | ⟨es,out,live,h⟩
    · obtain ⟨r,last,good⟩ := exit
      exact done last good
    apply fork out live
    intro e he
    obtain ⟨v,events,path,after⟩ := h e he
    apply segment path
    rcases after with exit | ⟨b,hb,lt⟩
    · exact exit
    · exact ih (rank b) (by omega) hb rfl

/-- Closed trees are enumerable at the depth furnished by the proof. -/
theorem collected {visit : State → Option (List Path)} {es : List Edge}
    (ok : ∀ e ∈ es, ∃ rs, visit e.2 = some rs) : ∃ paths, gather visit es = some paths := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨head,h⟩ := ok e (by simp)
    obtain ⟨tail,t⟩ := ih fun u hit => ok u (List.mem_cons_of_mem _ hit)
    exact ⟨head.map (Path.prepend e.1) ++ tail,by simp [gather,h,t]⟩

theorem enumerated {n : Nat} (tree : Closed p true n s) :
    ∃ paths, enumerate p true n s = some paths := by
  induction tree with
  | @done _ r _ last => exact ⟨[r],by simp [enumerate,last]⟩
  | more out live _ ih =>
    obtain ⟨paths,h⟩ := collected ih
    exact ⟨paths,by simp [enumerate,out,live,h]⟩

/-- None denotes a missing or incomplete tree. A negative verdict requires
    an actual path whose answer violates the requested condition. -/
def verify (p : Program) (s : State) (depth : Nat) (accept : List Cell → Bool) : Option Bool :=
  (enumerate p true depth s).map (fun paths => paths.all fun path => accept path.answer)

variable {accept : List Cell → Bool} {depth : Nat}

theorem reflects {b : Bool} (checked : verify p s depth accept = some b) :
    b = true ↔ Total p s (fun ys => accept ys = true) := by
  unfold verify at checked
  cases h : enumerate p true depth s with
  | none => simp [h] at checked
  | some paths =>
    obtain ⟨tree,mem⟩ := coverage h
    simp [h] at checked
    subst b
    simp only [List.all_eq_true,mem]
    exact ⟨fun good => ⟨⟨_,tree⟩,good⟩,fun ok => ok.2⟩

theorem complete :
    Total p s (fun ys => accept ys = true) ↔ ∃ d, verify p s d accept = some true := by
  constructor
  · intro ok
    obtain ⟨n,tree⟩ := ok.1
    obtain ⟨paths,h⟩ := enumerated tree
    have checked : verify p s n accept = some (paths.all (fun r => accept r.answer)) := by
      simp [verify,h]
    exact ⟨n,checked.trans (congrArg some ((reflects checked).mpr ok))⟩
  · rintro ⟨d,h⟩
    exact (reflects h).mp rfl

theorem counterexample (failed : verify p s depth accept = some false) :
    ∃ r, Walk p true s r ∧ accept r.answer = false := by
  cases h : enumerate p true depth s with
  | none => simp [verify,h] at failed
  | some paths =>
    obtain ⟨_,mem⟩ := coverage h
    simp [verify,h,List.all_eq_false] at failed
    obtain ⟨r,hit,bad⟩ := failed
    exact ⟨r,(mem r).mp hit,bad⟩

end ORProof.AllActions

run_cmd ORProof.audit `ORProof.AllActions.witness
run_cmd ORProof.audit `ORProof.AllActions.done
run_cmd ORProof.audit `ORProof.AllActions.fork
run_cmd ORProof.audit `ORProof.AllActions.singleton
run_cmd ORProof.audit `ORProof.AllActions.advance
run_cmd ORProof.audit `ORProof.AllActions.segment
run_cmd ORProof.audit `ORProof.AllActions.report
run_cmd ORProof.audit `ORProof.AllActions.ranked
run_cmd ORProof.audit `ORProof.AllActions.collected
run_cmd ORProof.audit `ORProof.AllActions.enumerated
run_cmd ORProof.audit `ORProof.AllActions.reflects
run_cmd ORProof.audit `ORProof.AllActions.complete
run_cmd ORProof.audit `ORProof.AllActions.counterexample
