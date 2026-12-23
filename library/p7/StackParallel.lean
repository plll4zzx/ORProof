import ORProof.StackMachine

/- Every right hand side sees the incoming frame. Only the commit pass
   threads a new store through the writes. Both passes preserve the site
   and retain the machine's actual work and event. -/
namespace ORProof.Auto
open StackMachine Segment

variable {p : Program} {f : Frame} {us : List Update} {ws : List Write}
  {j : Nat} {x old : Int} {t : Term} {env out : Store}

def Prepared (p : Program) (f : Frame) (us : List Update) (ws : List Write) :=
  ∀ a, ∃ b, us.mapM (prepare p f) a = some (ws,b) ∧ Keeps a b

def Applied (env : Store) (ws : List Write) (out : Store) :=
  ∀ a, ∃ b, ws.foldlM commit env a = some (out,b) ∧ Keeps a b

theorem prepareNil : Prepared p f [] [] :=
  fun a => ⟨a,rfl,rfl,rfl⟩

theorem prepareCons (v : Yields p f t x) (tail : Prepared p f us ws) :
    Prepared p f (⟨j,none,t⟩::us) ((j,none,x)::ws) := by
  intro a
  obtain ⟨b,ev,k⟩ := v a
  obtain ⟨c,es,l⟩ := tail b
  have head : prepare p f ⟨j,none,t⟩ a = some ((j,none,x),b) := by
    simp [prepare,Option.mapM,bind,StateT.bind,ev,pure,StateT.pure]
  refine ⟨c,?_,k.trans l⟩
  simp only [List.mapM_cons,bind,StateT.bind,head,Option.bind,es]
  rfl

theorem applyNil : Applied env [] env :=
  fun a => ⟨a,rfl,rfl,rfl⟩

theorem applyCons (slot : env[j]? = some (some [old]))
    (tail : Applied (env.set j (some [x])) ws out) :
    Applied env ((j,none,x)::ws) out := by
  intro a
  have room := (List.getElem?_eq_some_iff.mp slot).choose
  let b := {a with counts := {a.counts with writes := a.counts.writes+1}}
  have head : commit env (j,none,x) a = some (env.set j (some [x]),b) := by
    simp [commit,put,slot,room,bind,StateT.bind,guard,pure,StateT.pure,requireSome]
    rfl
  obtain ⟨c,es,l⟩ := tail b
  exact ⟨c,by simp only [List.foldlM_cons,bind,StateT.bind,head,Option.bind,es],l⟩

theorem parallelUpdate {proc : Proc} {bl : Block} (pc : At p f proc bl)
    (inst : bl.instr = .update us) (reads : Prepared p f us ws)
    (distinct : (ws.map (fun w => (w.1,w.2.1))).Nodup)
    (writes : Applied f.locals ws out) :
    Path p f {f with pc := bl.next, locals := out} [(f.proc,f.pc)] := by
  apply single pc
  intro s rest
  obtain ⟨b,ev,k⟩ := reads (startWork f rest)
  let logged := {b with event := {b.event with writes := ws}}
  obtain ⟨c,es,l⟩ := writes logged
  refine ⟨c,?_,l.1.trans k.1,l.2.trans k.2⟩
  simp only [perform,inst,bind,StateT.bind,ev,Option.bind,guard,if_pos distinct]
  change ((ws.foldlM commit f.locals logged).bind _) = _
  rw [es]
  rfl

macro "scalar_parallel" : tactic => `(tactic| (
  apply via
  · apply parallelUpdate
    · constructor <;> rfl
    · rfl
    · repeat' first | apply prepareNil | (apply prepareCons; · stack_rhs)
    · exact of_decide_eq_true rfl
    · repeat' first | apply applyNil | (apply applyCons; · rfl)))

/- Extend the scalar loop dispatcher for simultaneous updates. Other
   instructions, including single writes, retain their existing rules. -/
open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| scalar_next) => withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    unless goal.isAppOfArity ``From 3 do throwUnsupportedSyntax
    let args := goal.getAppArgs
    let op ← whnf (← mkAppM ``instruction #[args[0]!,args[1]!])
    unless op.isAppOf ``Option.some do throwUnsupportedSyntax
    let inst ← whnf op.appArg!
    unless inst.isAppOf ``Instr.update do throwUnsupportedSyntax
    let us ← whnf inst.appArg!
    unless us.isAppOf ``List.cons && (← whnf us.appArg!).isAppOf ``List.cons do
      throwUnsupportedSyntax
    evalTactic (← `(tactic| scalar_parallel))

end ORProof.Auto
run_cmd ORProof.audit `ORProof.Auto.prepareNil
run_cmd ORProof.audit `ORProof.Auto.prepareCons
run_cmd ORProof.audit `ORProof.Auto.applyNil
run_cmd ORProof.audit `ORProof.Auto.applyCons
run_cmd ORProof.audit `ORProof.Auto.parallelUpdate
