import ORProof.StackDecode

/- Successful enumeration is a certificate for the whole tree, including unselected edges. -/
namespace ORProof.StackPaths
open ORProof.StackMachine

structure Pick where
  allowed : List Nat
  preferred : Option Nat
  action : Option Nat
  fallback : Bool
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

structure Mark where
  event : Event
  pick : Option Pick
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

structure Path where
  events : List Mark
  answer : List Cell
  account : Account
  deriving DecidableEq, Lean.FromJson, Lean.ToExpr

def Path.prepend (m : Mark) (r : Path) : Path := {r with events := m :: r.events}

def preferred (r : Path) : Bool :=
  r.events.all fun m => match m.pick with
    | none => true
    | some c => c.action == c.preferred

structure Menu where
  choices : List Nat := []
  best : Option (Nat × Int) := none

def menu (p : Program) (f : Frame) (slot : Nat) (size test score : Term) : Eval Menu := do
  let n ← value p f size
  guard (0 ≤ n)
  (List.range n.toNat).foldlM (fun (m : Menu) (i : Nat) => do
    let trial := {f with locals := ← put f.locals slot [i]}
    if (← value p trial test) == 0 then return m
    let cost ← value p trial score
    let best ← match m.best with
      | none => pure (i,cost)
      | some a => do
        modifyCounts fun c => {c with comparisons := c.comparisons+1}
        pure (if cost < a.2 then (i,cost) else a)
    return ⟨i :: m.choices, some best⟩) {}

abbrev Edge := Mark × State
abbrev Node := Sum Path (List Edge)

/-- The contract chooses the successors. The execution log supplies no guards or scores. -/
def view (p : Program) (all : Bool) (s : State) : Option Node := do
  match s.stack with
  | [] => return .inl ⟨[], ← s.answer, s.account⟩
  | f :: rest =>
    let proc ← p.procs[f.proc]?
    let b ← proc.blocks[f.pc]?
    match b.instr with
    | .choose slot size test score fallback =>
      let (m,w) ← menu p f slot size test score
        {event := {proc := f.proc, pc := f.pc, depth := s.stack.length}}
      match m.best with
      | none =>
        guard (fallback && m.choices.isEmpty)
        let t ← charge (back s {f with pc := b.alt} rest) w
        return .inr [(⟨w.event,some ⟨[],none,none,true⟩⟩, t)]
      | some (best,_) =>
        let allowed := m.choices.reverse
        guard (allowed.contains best)
        let domain := if all then allowed else [best]
        let w := {w with counts := {w.counts with writes := w.counts.writes+1}}
        let edges ← domain.mapM fun i => do
          let child := {f with pc := b.next, locals := f.locals.set slot (some [i])}
          let t ← charge (back s child rest) w
          let mark : Mark := ⟨w.event,some ⟨allowed,some best,some i,false⟩⟩
          return (mark,t)
        return .inr edges
    | _ =>
      let (e,t) ← step p s
      return .inr [(⟨e,none⟩,t)]

/-- Unbounded execution relation, independent of the enumeration budget. -/
inductive Walk (p : Program) (all : Bool) : State → Path → Prop where
  | done {s r} (h : view p all s = some (.inl r)) : Walk p all s r
  | more {s es m t r} (h : view p all s = some (.inr es))
      (edge : (m,t) ∈ es) (rest : Walk p all t r) : Walk p all s (r.prepend m)

/-- Every reachable fork has children, every child terminates, and no step is stuck. -/
inductive Closed (p : Program) (all : Bool) : Nat → State → Prop where
  | done {s r n} (h : view p all s = some (.inl r)) : Closed p all (n+1) s
  | more {s es n} (h : view p all s = some (.inr es)) (live : es ≠ [])
      (next : ∀ e ∈ es, Closed p all n e.2) : Closed p all (n+1) s

def gather (visit : State → Option (List Path)) : List Edge → Option (List Path)
  | [] => some []
  | (m,t)::es => do
    let rs ← visit t
    let tail ← gather visit es
    return rs.map (Path.prepend m) ++ tail

def enumerate (p : Program) (all : Bool) : Nat → State → Option (List Path)
  | 0, _ => none
  | n+1, s => do
    match ← view p all s with
    | .inl r => return [r]
    | .inr es =>
      if es.isEmpty then none else gather (enumerate p all n) es

theorem gathered {visit : State → Option (List Path)} {es : List Edge} {rs : List Path}
    (h : gather visit es = some rs) :
    (∀ e ∈ es, ∃ ys, visit e.2 = some ys) ∧
    (∀ r, r ∈ rs ↔ ∃ e ∈ es, ∃ ys, visit e.2 = some ys ∧ ∃ y ∈ ys, y.prepend e.1 = r) := by
  induction es generalizing rs with
  | nil => simp [gather] at h; simp [h]
  | cons e es ih =>
    rcases e with ⟨m,t⟩
    cases hv : visit t with
    | none => simp [gather,hv] at h
    | some ys =>
      cases ht : gather visit es with
      | none => simp [gather,hv,ht] at h
      | some zs =>
        simp [gather,hv,ht] at h
        subst rs
        obtain ⟨success,mem⟩ := ih ht
        constructor
        · intro e he
          rcases List.mem_cons.mp he with rfl | ht'
          · exact ⟨ys,hv⟩
          · exact success e ht'
        · intro r
          simp only [List.mem_append,List.mem_map,mem,List.mem_cons]
          constructor
          · rintro (a | ⟨e,he,tail⟩)
            · exact ⟨(m,t),Or.inl rfl,ys,hv,a⟩
            · exact ⟨e,Or.inr he,tail⟩
          · rintro ⟨e,he,vs,hvs,b⟩
            rcases he with rfl | he
            · simp [hv] at hvs
              subst vs
              exact Or.inl b
            · exact Or.inr ⟨e,he,vs,hvs,b⟩

theorem coverage {p : Program} {all : Bool} {n : Nat} {s : State} {rs : List Path}
    (ok : enumerate p all n s = some rs) :
    Closed p all n s ∧ (∀ r, r ∈ rs ↔ Walk p all s r) := by
  induction n generalizing s rs with
  | zero => simp [enumerate] at ok
  | succ n ih =>
    cases hv : view p all s with
    | none => simp [enumerate,hv] at ok
    | some node =>
      cases node with
      | inl x =>
        simp [enumerate,hv] at ok
        subst rs
        refine ⟨.done hv, ?_⟩
        intro r
        rw [List.mem_singleton]
        constructor
        · rintro rfl; exact .done hv
        · intro walk
          cases walk with
          | done h => simpa [hv] using h.symm
          | more h => simp [hv] at h
      | inr es =>
        have live : es ≠ [] := by
          intro h; subst es; simp [enumerate,hv] at ok
        have done : gather (enumerate p all n) es = some rs := by
          simpa [enumerate,hv,live] using ok
        obtain ⟨success,mem⟩ := gathered done
        constructor
        · apply Closed.more hv live
          intro e he
          obtain ⟨ys,hy⟩ := success e he
          exact (ih hy).1
        · intro r
          rw [mem]
          constructor
          · rintro ⟨⟨m,t⟩,he,ys,hy,y,hmem,rfl⟩
            exact .more hv he (((ih hy).2 y).mp hmem)
          · intro walk
            cases walk with
            | done h => simp [hv] at h
            | @more _ fs m t y h edge tail =>
              have eq : fs = es := by simpa [hv] using h.symm
              subst fs
              obtain ⟨ys,hy⟩ := success (m,t) edge
              exact ⟨(m,t),edge,ys,hy,y,((ih hy).2 y).mpr tail,rfl⟩

structure Bundle where
  paths : List Path
  selected : Nat
  maxSteps : Nat
  deriving Lean.FromJson, Lean.ToExpr

def check (p : Program) (all : Bool) (b : Bundle) : Bool :=
  match start p with
  | none => false
  | some s =>
    match enumerate p all (b.maxSteps+1) s, b.paths[b.selected]? with
    | some rs, some chosen =>
      decide (rs = b.paths ∧ b.paths.filter preferred = [chosen]) &&
        b.paths.all (fun r => decide (r.account.total.steps = r.events.length ∧
                                       r.account.total.steps ≤ b.maxSteps)) &&
        b.paths.any (fun r => r.account.total.steps == b.maxSteps)
    | _,_ => false

def Certified (p : Program) (all : Bool) (b : Bundle) : Prop :=
  ∃ s chosen, start p = some s ∧ b.paths[b.selected]? = some chosen ∧
    Closed p all (b.maxSteps+1) s ∧
    (∀ r, r ∈ b.paths ↔ Walk p all s r) ∧
    (∀ r, Walk p all s r ∧ preferred r = true ↔ r = chosen) ∧
    (∀ r, Walk p all s r → r.account.total.steps = r.events.length ∧
       r.account.total.steps ≤ b.maxSteps) ∧
    (∃ r, Walk p all s r ∧ r.account.total.steps = b.maxSteps)

theorem certified {p : Program} {all : Bool} {b : Bundle}
    (h : check p all b = true) : Certified p all b := by
  cases hs : start p with
  | none => simp [check,hs] at h
  | some s =>
    cases he : enumerate p all (b.maxSteps+1) s with
    | none => simp [check,hs,he] at h
    | some rs =>
      cases hi : b.paths[b.selected]? with
      | none => simp [check,hs,he,hi] at h
      | some chosen =>
        simp only [check,hs,he,hi,Bool.and_eq_true,decide_eq_true_eq,
                   List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
        obtain ⟨⟨⟨rfl,pref⟩,upper⟩,w,hw,hit⟩ := h
        obtain ⟨closed,mem⟩ := coverage he
        refine ⟨s,chosen,hs,hi,closed,mem,?_,?_,w,(mem w).mp hw,hit⟩
        · intro r
          rw [← mem, ← List.mem_filter, pref, List.mem_singleton]
        · intro r hr
          exact upper r ((mem r).mpr hr)

open Lean

elab "readStackPaths " str:str : term => do
  let result := Json.parse str.getString >>= fromJson? (α := Bundle)
  match result with
  | .ok b => return toExpr b
  | .error e => throwError e

elab "readActionContract " raw:str : term => do
  let read := do
    let contract ← Json.parse raw.getString
    contract.getObjValAs? String "actions"
  match read with
  | .ok "all" => return toExpr true
  | .ok "fixed" => return toExpr false
  | _ => throwError "expected all or fixed actions"

end ORProof.StackPaths
