import ORProof.FamilyCost
import ORProof.StackPaths

namespace ORProof.ScalarExecution
open FamilyCost StackMachine

/- Executing a total segment with enough depth always succeeds. A call can
   have many outcomes, so choose a depth sufficient for every continuation. -/
variable {S R : Type} {body : S → Code S R}

def Stable (f : Nat → Option (Outputs R)) :=
  ∃ d xs, ∀ n ≥ d, f n = some xs

theorem resumeStable (k : R → Nat → Option (Outputs R)) (xs : Outputs R)
    (h : ∀ x m, (x,m) ∈ xs → Stable (k x)) :
    Stable (fun n => resumeAll (fun x => k x n) xs) := by
  induction xs with
  | nil => exact ⟨0,[],fun _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨x,m⟩ := a
    obtain ⟨d,ys,left⟩ := h x m List.mem_cons_self
    obtain ⟨e,zs,right⟩ := ih (fun y t hit => h y t (List.mem_cons_of_mem _ hit))
    refine ⟨max d e,ys.map (fun y => (y.1,m+y.2)) ++ zs,?_⟩
    intro n hn
    simp [resumeAll,left n (by omega),right n (by omega)]

theorem stable {c : Code S R} (h : Total body c) :
    Stable (fun n => compute body n c) := by
  induction h with
  | done r =>
    refine ⟨1,[(r,0)],?_⟩
    rintro (_|n) hn
    · omega
    · rfl
  | tick _ ih =>
    obtain ⟨d,xs,ok⟩ := ih
    refine ⟨d+1,xs.map (fun y => (y.1,y.2+1)),?_⟩
    rintro (_|n) hn
    · omega
    · simp [compute,ok n (by omega)]
  | @test b l r _ _ il ir =>
    cases b
    · obtain ⟨d,xs,ok⟩ := ir (by decide)
      refine ⟨d+1,xs,?_⟩
      rintro (_|n) hn
      · omega
      · exact ok n (by omega)
    · obtain ⟨d,xs,ok⟩ := il rfl
      refine ⟨d+1,xs,?_⟩
      rintro (_|n) hn
      · omega
      · exact ok n (by omega)
  | both _ _ il ir =>
    obtain ⟨d,xs,left⟩ := il
    obtain ⟨e,ys,right⟩ := ir
    refine ⟨max d e + 1,xs ++ ys,?_⟩
    rintro (_|n) hn
    · omega
    · simp [compute,left n (by omega),right n (by omega)]
  | @invoke s k _ _ call cont =>
    obtain ⟨d,xs,sub⟩ := call
    obtain ⟨e,ys,tail⟩ := resumeStable (fun x n => compute body n (k x)) xs
      (fun x m hit => cont x m ((compute_exact (sub d (by omega)) x m).mp hit))
    refine ⟨max d e + 1,ys,?_⟩
    rintro (_|n) hn
    · omega
    · simp [compute,sub n (by omega),tail n (by omega)]

/- A separate interpreter for decoded scalar blocks. A slice ends at a loop
   head, a call (with a saved continuation), or a return. Only live writes
   escape a loop. The finite depth bounds straight-line *translation*, not
   the number of iterations or recursive invocations. -/
abbrev Slots := List Int
structure Layout (S R : Type) where
  site : Nat → Option Nat → R → S
  pack : Slots → Int → R
  unpack : R → Slots
  result : R → Int

def value (p s : Slots) : Term → Int
  | .num x => x
  | .load (.input i) => p.getD i 0
  | .load (.slot i) => s.getD i 0
  | .bin .add a b => value p s a + value p s b
  | .bin .sub a b => value p s a - value p s b
  | .bin .mul a b => value p s a * value p s b
  | _ => 0 -- excluded by scalar elaboration

abbrev Guard := (q : Prop) ×' Decidable q

def disj (a b : Guard) : Guard :=
  ⟨a.1 ∨ b.1, @instDecidableOr _ _ a.2 b.2⟩

def predicate (p s : Slots) : Term → Guard
  | .bin .eq a b => ⟨value p s a = value p s b, inferInstance⟩
  | .bin .le a b => ⟨value p s a ≤ value p s b, inferInstance⟩
  | .bin .lt a b => ⟨value p s a < value p s b, inferInstance⟩
  | .bin .both a b =>
    let x := predicate p s a
    let y := predicate p s b
    ⟨x.1 ∧ y.1, @instDecidableAnd _ _ x.2 y.2⟩
  | .bin .either a b => disj (predicate p s a) (predicate p s b)
  | .num 1 => ⟨True,inferInstance⟩
  | _ => ⟨False,inferInstance⟩

def branch (g : Guard) (a b : Code S R) := Code.test (@decide g.1 g.2) a b

def enabled : List (Guard × Code S R) → Guard
  | [] => ⟨False,inferInstance⟩
  | [(g,_)] => g
  | (g,_)::xs => disj g (enabled xs)

def choices (fallback : Code S R) : List (Guard × Code S R) → Code S R
  | [] => fallback
  | [(g,c)] => branch g c fallback
  | (g,c)::xs => branch g (branch (enabled xs) (.both c (choices .stuck xs)) c)
      (choices fallback xs)

def transfer (slots : List Nat) (dest src : Slots) :=
  slots.foldl (fun s i => s.set i (src.getD i 0)) dest

-- Follow both arms up to the enclosing back edge. Initializers and call
-- destinations allocate block-local slots and cannot escape the loop.
def footprint (proc : Proc) (head first : Nat) : List Nat :=
  let grow := fun (seen : List Nat) (_ : Nat) =>
    (seen ++ seen.flatMap fun pc =>
      if pc == head then [] else
      match proc.blocks[pc]? with
      | none => []
      | some b =>
        match b.instr with
        | .branch _ | .loop .. | .choose _ _ _ _ true => [b.next,b.alt]
        | .ret _ | .finish _ => []
        | _ => [b.next]).eraseDups
  let reach := (List.range proc.blocks.length).foldl grow [first]
  (List.range proc.slots).filter fun slot =>
    reach.any fun pc =>
      match proc.blocks[pc]? with
      | some ⟨.update ws,_,_⟩ => ws.any (fun w => w.slot == slot)
      | some ⟨.choose k _ _ _ _,_,_⟩ => k == slot
      | _ => false

def walk (l : Layout S R) (ps : List Proc) (p : Slots) (i : Nat)
    (proc : Proc) (head : Option Nat) (start : Slots) :
    Nat → Nat → Slots → Code S R
  | 0, _, _ => .stuck
  | depth+1, pc, s =>
    let go := walk l ps p i proc head start depth
    let val := value p s
    let test := predicate p s
    match proc.blocks[pc]? with
    | none => .stuck
    | some b =>
      match b.instr with
      | .init k false none t => .tick (go b.next (s.set k (val t)))
      | .update ws =>
        .tick (go b.next (ws.foldl (fun dest w => dest.set w.slot (val w.rhs)) s))
      | .branch g => .tick (branch (test g) (go b.next s) (go b.alt s))
      | .check g => .tick (branch (test g) (go b.next s) .stuck)
      | .phase _ => .tick (go b.next s)
      | .choose slot (.num n) g _ fallback =>
        let arms := (List.range n.toNat).map fun (j : Nat) =>
          let t := s.set slot j
          (predicate p t g,go b.next t)
        .tick (choices (if fallback then go b.alt s else .stuck) arms)
      | .call k j args recurs =>
        match ps[j]? with
        | none => .stuck
        | some child =>
          let frame := (child.params.zip args).foldl
            (fun dest a => dest.set a.1.1 (val a.2)) (List.replicate child.slots 0)
          let call := Code.invoke (l.site j none (l.pack frame 0))
            (fun r => go b.next (s.set k (l.result r)))
          .tick (if recurs then
            match child.rank,proc.rank with
            | some a,some b => .test (decide (value p frame a < val b)) call .stuck
            | _,_ => .stuck
          else call)
      | .loop _ _ rank =>
        let target := l.site i (some pc)
        let slots := footprint proc pc b.next
        if head == some pc then
          let t := transfer slots start s
          .test (decide (value p t rank < value p start rank))
            (.invoke (target (l.pack t 0)) Code.done) .stuck
        else
          .invoke (target (l.pack s 0)) fun r => go b.alt (transfer slots s (l.unpack r))
      | .ret t | .finish [t] => .tick (.done (l.pack [] (val t)))
      | _ => .stuck

def segmentOf (l : Layout S R) (ps : List Proc) (p : Slots)
    (i : Nat) (head : Option Nat) (r : R) : Code S R :=
  match ps[i]? with
  | none => .stuck
  | some proc =>
    let s := (l.unpack r).take proc.slots
    let go := walk l ps p i proc head s 129
    match head with
    | none => go proc.entry s
    | some pc =>
      match proc.blocks[pc]? with
      | some ⟨.loop g _ _,next,_⟩ => .tick (branch (predicate p s g) (go next s) (.done r))
      | _ => .stuck

end ORProof.ScalarExecution

namespace ORProof.ScalarExecution
open FamilyCost

/-- Isolate the precondition of one callee, preserving the guards and the
    postconditions of all earlier calls. The complete wp is checked separately. -/
def demands {S R : Type} (a : Spec S R) (focus : S → Bool) : Code S R → Prop
  | .done _ | .stuck => True
  | .tick c => demands a focus c
  | .test b l r => (b → demands a focus l) ∧ (¬b → demands a focus r)
  | .both l r => demands a focus l ∧ demands a focus r
  | .invoke s k => (focus s → a.pre s) ∧ ∀ x, a.post s x → demands a focus (k x)

end ORProof.ScalarExecution
