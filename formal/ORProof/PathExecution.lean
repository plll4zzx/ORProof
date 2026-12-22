import ORProof.Paths

/- One ordered enumeration, with every enabled action or the first minimum.
   An unsuccessful leaf remains visible. It never contributes an empty list. -/
namespace ORProof.PathExecution
open Lean ORProof.Paths

structure Event where
  pc : Nat
  taken : Option Bool := none
  rank : Option Int := none
  allowed : List Int := []
  preferred : Option Int := none
  action : Option Int := none
  writes : List (Nat × Int) := []
  deriving DecidableEq, FromJson, ToExpr

inductive Code (S : Type) where
  | back (s : S)
  | answer (pc : Nat) (x : Int)
  | stuck
  | step (e : Event) (tail : Code S)
  | test (pc : Nat) (rank : Option Int) (b : Bool) (yes no : Code S)
  | offer (pc n : Nat) (g : Int → Bool) (score : Int → Int) (k : Int → Code S) (fallback : Code S)

variable {S : Type}

def erase : Code S → Tree S
  | .back s => .back s
  | .answer _ x => .answer x
  | .stuck => .stuck
  | .step _ t => erase t
  | .test _ _ b l r => .test (b = true) (erase l) (erase r)
  | .offer _ n g _ k f => .offer n (fun a => g a = true) (fun a => erase (k a)) (erase f)

inductive UnitCost where
  | steps
  | writes

def charge (u : UnitCost) (writes : Nat) :=
  match u with
  | .steps => 1
  | .writes => writes

def spent (u : UnitCost) (es : List Event) :=
  (es.map fun e => charge u (e.writes.length + e.action.toList.length)).sum

theorem spent_append (u : UnitCost) (xs ys : List Event) :
    spent u (xs ++ ys) = spent u xs + spent u ys := by
  induction xs with
  | nil => simp [spent]
  | cons a xs ih => simp [spent,Nat.add_assoc] at *; rw [ih]

theorem steps_length (es : List Event) : spent .steps es = es.length := by
  induction es with
  | nil => rfl
  | cons a es ih => simp [spent,charge] at *; omega

/-- Each instruction spends its charge before the successor starts.
    A successful choice writes one slot. A fallback leaves it untouched. -/
def Bound (u : UnitCost) : Code S → Nat → Prop
  | .back _, _ | .stuck, _ => True
  | .answer .., m => charge u 0 ≤ m
  | .step e t, m =>
      let c := charge u (e.writes.length + e.action.toList.length)
      c ≤ m ∧ Bound u t (m-c)
  | .test _ _ _ l r, m =>
      charge u 0 ≤ m ∧ Bound u l (m-charge u 0) ∧ Bound u r (m-charge u 0)
  | .offer _ _ _ _ k f, m =>
      charge u 1 ≤ m ∧ (∀ a, Bound u (k a) (m-charge u 1)) ∧
      charge u 0 ≤ m ∧ Bound u f (m-charge u 0)

inductive Exit (S : Type) where
  | back (s : S)
  | answer (x : Int)
  | failed

structure Segment (S : Type) where
  events : List Event
  exit : Exit S

def prepend (e : Event) (q : Segment S) : Segment S := ⟨e :: q.events, q.exit⟩

def candidates (n : Nat) (g : Int → Bool) :=
  ((List.range n).map (fun i : Nat => (i : Int))).filter g

theorem candidate_iff (n : Nat) (g : Int → Bool) (a : Int) :
    a ∈ candidates n g ↔ enabled n (fun x => g x = true) a := by
  simp only [candidates, List.mem_filter, List.mem_map, List.mem_range, enabled]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨⟨a.toNat, by omega, by omega⟩,h⟩

def domain (all : Bool) (xs : List Int) (score : Int → Int) :=
  if all then xs else (pick score xs).toList

theorem subset (all : Bool) (xs : List Int) (score : Int → Int) :
    domain all xs score ⊆ xs := by
  cases all
  · have h := pick_spec score xs
    unfold domain
    cases e : pick score xs with
    | none => simp
    | some a =>
      rw [e] at h
      simp [h.1]
  · exact List.Subset.refl _

theorem empty_iff (all : Bool) (xs : List Int) (score : Int → Int) :
    domain all xs score = [] ↔ xs = [] := by
  constructor
  · intro eq
    cases all
    · have h := pick_spec score xs
      cases e : pick score xs with
      | none => rw [e] at h; exact h
      | some a => simp [domain,e] at eq
    · exact eq
  · rintro rfl
    cases all <;> rfl

def walk (all : Bool) : Code S → List (Segment S)
  | .back s => [⟨[], .back s⟩]
  | .answer pc x => [⟨[{pc}], .answer x⟩]
  | .stuck => [⟨[], .failed⟩]
  | .step e t => (walk all t).map (prepend e)
  | .test pc rank b l r =>
    (if b then walk all l else walk all r).map (prepend {pc, rank, taken := some b})
  | .offer pc n g score k f =>
    let xs := candidates n g
    let event : Event := {pc, allowed := xs, preferred := pick score xs}
    if xs.isEmpty then (walk all f).map (prepend event)
    else (domain all xs score).flatMap fun a =>
      (walk all (k a)).map (prepend {event with action := some a})

theorem progress (all : Bool) (t : Code S) : ∃ q, q ∈ walk all t := by
  induction t with
  | back | answer | stuck => exact ⟨_,List.mem_cons_self⟩
  | step e t ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨_,List.mem_map_of_mem hq⟩
  | test _ _ b _ _ hl hr =>
    cases b
    · obtain ⟨q,hq⟩ := hr
      exact ⟨_,List.mem_map_of_mem hq⟩
    · obtain ⟨q,hq⟩ := hl
      exact ⟨_,List.mem_map_of_mem hq⟩
  | offer _ n g score _ _ hk hf =>
    simp only [walk, List.isEmpty_iff]
    split
    · obtain ⟨q,hq⟩ := hf
      exact ⟨_,List.mem_map_of_mem hq⟩
    · rename_i h
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (mt (empty_iff all _ score).mp h)
      obtain ⟨q,hq⟩ := hk a
      exact ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hq⟩⟩

def Good (again : S → Prop) (post : Int → Prop) : Exit S → Prop
  | .back s => again s
  | .answer x => post x
  | .failed => False

theorem coverage (again : S → Prop) (post : Int → Prop) (t : Code S) :
    wp again post (erase t) ↔ ∀ q ∈ walk true t, Good again post q.exit := by
  induction t with
  | back | answer | stuck => simp [walk,erase,wp,Good]
  | step e t ih => simpa [walk,erase,prepend] using ih
  | test _ _ b _ _ hl hr => cases b <;> simp [walk,erase,wp,prepend,hl,hr]
  | offer _ n g score _ _ hk hf =>
    have absent : (¬∃ a, enabled n (fun x => g x = true) a) ↔ candidates n g = [] := by
      simp only [← candidate_iff]
      exact ⟨fun h => Classical.byContradiction fun hn => h (List.exists_mem_of_ne_nil _ hn),
        fun e => by simp [e]⟩
    simp only [walk,erase,wp,absent, List.isEmpty_iff]
    split
    · rename_i eq
      simp [← candidate_iff,eq,hf,prepend]
    · rename_i ne
      simp only [ne, false_implies, and_true, ← candidate_iff, hk, domain, if_true,
        List.forall_mem_flatMap, List.forall_mem_map, prepend]

theorem default_covered (all : Bool) (t : Code S) : walk all t ⊆ walk true t := by
  induction t with
  | back | answer | stuck => exact List.Subset.refl _
  | step _ _ ih => exact List.map_subset _ ih
  | test _ _ b _ _ hl hr =>
    cases b
    · exact List.map_subset _ hr
    · exact List.map_subset _ hl
  | offer _ n g score _ _ hk hf =>
    simp only [walk]
    split
    · exact List.map_subset _ hf
    · intro q h
      obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨a,subset all _ score ha,List.map_subset _ (hk a) hq⟩

theorem spent_cons (u : UnitCost) (e : Event) (es : List Event) :
    spent u (e :: es) = charge u (e.writes.length + e.action.toList.length) + spent u es := by
  simp [spent]

private theorem add_charge {c tail m : Nat} (a : c ≤ m) (b : tail ≤ m-c) : c + tail ≤ m := by
  omega

theorem cost (u : UnitCost) (all : Bool) (t : Code S) (m : Nat) (h : Bound u t m) :
    ∀ q ∈ walk all t, spent u q.events ≤ m := by
  induction t generalizing m with
  | back | stuck => simp [walk,spent]
  | answer => simpa [walk,spent] using h
  | step _ _ ih =>
    simp only [walk,List.forall_mem_map,prepend,spent_cons]
    exact fun q hq => add_charge h.1 (ih _ h.2 q hq)
  | test _ _ b _ _ hl hr =>
    cases b <;> simp only [walk, Bool.false_eq_true, if_false, if_true, List.forall_mem_map,
      prepend, spent_cons]
    · exact fun q hq => add_charge h.1 (hr _ h.2.2 q hq)
    · exact fun q hq => add_charge h.1 (hl _ h.2.1 q hq)
  | offer _ _ _ _ _ _ hk hf =>
    simp only [walk]
    split
    · simp only [List.forall_mem_map,prepend,spent_cons]
      exact fun q hq => add_charge h.2.2.1 (hf _ h.2.2.2 q hq)
    · simp only [List.forall_mem_flatMap,List.forall_mem_map,prepend,spent_cons]
      exact fun a _ q hq => add_charge h.1 (hk a _ (h.2.1 a) q hq)

structure Outcome where
  events : List Event
  visits : Nat
  answer : Option Int
  deriving DecidableEq, FromJson, ToExpr

def extend (es : List Event) (o : Outcome) : Outcome :=
  ⟨es ++ o.events, o.visits + 1, o.answer⟩

def resume (next : S → List Outcome) (q : Segment S) :=
  match q.exit with
  | .back s => (next s).map (extend q.events)
  | .answer x => [⟨q.events, 1, some x⟩]
  | .failed => [⟨q.events, 1, none⟩]

def execute (all : Bool) (body : S → Code S) : Nat → S → List Outcome
  | 0, _ => [⟨[], 0, none⟩]
  | n+1, s => (walk all (body s)).flatMap (resume (execute all body n))

theorem nonempty (all : Bool) (body : S → Code S) (n : Nat) (s : S) :
    ∃ o, o ∈ execute all body n s := by
  induction n generalizing s with
  | zero => exact ⟨_,List.mem_cons_self⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := progress all (body s)
    suffices ∃ o, o ∈ resume (execute all body n) q by
      obtain ⟨o,ho⟩ := this
      exact ⟨o,List.mem_flatMap.mpr ⟨q,hq,ho⟩⟩
    unfold resume
    cases q.exit with
    | back t =>
      obtain ⟨o,ho⟩ := ih t
      exact ⟨_,List.mem_map_of_mem ho⟩
    | _ => exact ⟨_,List.mem_cons_self⟩

theorem included (all : Bool) (body : S → Code S) (n : Nat) (s : S) :
    execute all body n s ⊆ execute true body n s := by
  induction n generalizing s with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    intro o ho
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp ho
    apply List.mem_flatMap.mpr
    refine ⟨q,default_covered all _ hq,?_⟩
    unfold resume at h ⊢
    cases e : q.exit <;> rw [e] at h
    case back t => exact List.map_subset _ (ih t) h
    all_goals exact h

def Valid (u : UnitCost) (post : Int → Prop) (m n : Nat) (o : Outcome) :=
  (∃ x, o.answer = some x ∧ post x) ∧ 0 < o.visits ∧ o.visits ≤ n ∧
    spent u o.events ≤ m * o.visits

theorem sound (u : UnitCost) (body : S → Code S) (inv : S → Prop) (rank : S → Int)
    (post : Int → Prop) (m : Nat) (bound : ∀ s, Bound u (body s) m)
    (n : Nat) (s : S) (ok : Within (fun t => erase (body t)) inv rank post n s) :
    ∀ all o, o ∈ execute all body n s → Valid u post m n o := by
  induction n generalizing s with
  | zero => exact False.elim ok
  | succ n ih =>
    intro all o mem
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp mem
    have len := cost u all _ m (bound s) q hq
    have good := (coverage _ post (body s)).mp ok.2.2 q (default_covered all _ hq)
    unfold resume at h
    cases e : q.exit with
    | failed =>
      rw [e] at good
      exact False.elim good
    | answer x =>
      rw [e] at good h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨⟨x,rfl,good⟩,Nat.zero_lt_succ _,Nat.succ_le_succ (Nat.zero_le _),
        by simpa using len⟩
    | back t =>
      rw [e] at good h
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
      obtain ⟨result,_,visits,steps⟩ := ih t good.2 all tail ht
      refine ⟨result,Nat.zero_lt_succ _,Nat.succ_le_succ visits,?_⟩
      simp only [extend,spent_append,Nat.mul_succ]
      omega

elab "readOutcomesJson " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Outcome)) with
  | .ok v => return toExpr v
  | .error e => throwError e

/-- Successful terminating paths, with no fuel parameter. -/
inductive Runs (all : Bool) (body : S → Code S) : S → Outcome → Prop where
  | stop {s es x} (h : (⟨es,.answer x⟩ : Segment S) ∈ walk all (body s)) :
      Runs all body s ⟨es,1,some x⟩
  | loop {s es t o} (h : (⟨es,.back t⟩ : Segment S) ∈ walk all (body s))
      (tail : Runs all body t o) : Runs all body s (extend es o)

theorem exact_paths (body : S → Code S) (inv : S → Prop) (rank : S → Int)
    (post : Int → Prop) (n : Nat) (s : S)
    (ok : Within (fun t => erase (body t)) inv rank post n s) :
    ∀ all o, o ∈ execute all body n s ↔ Runs all body s o := by
  induction n generalizing s with
  | zero => exact False.elim ok
  | succ n ih =>
    intro all o
    have safe := fun q h => (coverage _ post (body s)).mp ok.2.2 q (default_covered all _ h)
    constructor
    · intro mem
      obtain ⟨⟨es,e⟩,he,h⟩ := List.mem_flatMap.mp mem
      have good := safe _ he
      cases e with
      | failed => exact False.elim good
      | answer x =>
        obtain rfl := List.mem_singleton.mp h
        exact .stop he
      | back t =>
        obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
        exact .loop he ((ih t good.2 all tail).mp ht)
    · intro run
      apply List.mem_flatMap.mpr
      cases run with
      | stop he => exact ⟨_,he,List.mem_cons_self⟩
      | loop he tail =>
        exact ⟨_,he,List.mem_map_of_mem ((ih _ (safe _ he).2 all _).mpr tail)⟩

theorem preferred_segment (t : Code S) : ∃ q, walk false t = [q] := by
  induction t with
  | back | answer | stuck => exact ⟨_,rfl⟩
  | step e _ ih =>
    obtain ⟨q,h⟩ := ih
    simp [walk,h]
  | test _ _ b _ _ hl hr =>
    obtain ⟨l,el⟩ := hl
    obtain ⟨r,er⟩ := hr
    cases b <;> simp [walk,el,er]
  | offer _ n g score _ _ hk hf =>
    simp only [walk,List.isEmpty_iff]
    split
    · obtain ⟨q,h⟩ := hf
      simp [h]
    · rename_i ne
      have best := pick_spec score (candidates n g)
      cases e : pick score (candidates n g) with
      | none =>
        rw [e] at best
        exact False.elim (ne best)
      | some a =>
        obtain ⟨q,h⟩ := hk a
        simp [domain,e,h]

theorem preferred_path (body : S → Code S) (n : Nat) (s : S) :
    ∃ o, execute false body n s = [o] := by
  induction n generalizing s with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨⟨es,e⟩,he⟩ := preferred_segment (body s)
    cases e with
    | back t =>
      obtain ⟨o,ho⟩ := ih t
      simp [execute,he,resume,ho]
    | _ => simp [execute,he,resume]

/-- The bound counts interpreter block steps or scalar writes per execution.
    The prefix consists of the declarations executed once before the loop. -/
def Certified (u : UnitCost) (body : S → Code S) (start : S) (post : Int → Prop) (fuel width setupSteps : Nat) :=
  (∃ o, execute false body fuel start = [o] ∧ o ∈ execute true body fuel start) ∧
  ∀ all o, (o ∈ execute all body fuel start ↔ Runs all body start o) ∧
    (Runs all body start o → Valid u post width fuel o ∧
      setupSteps + spent u o.events ≤ setupSteps + width * fuel)

theorem certified (u : UnitCost) (body : S → Code S) (inv : S → Prop) (rank : S → Int)
    (post : Int → Prop) (start : S) (fuel width setupSteps : Nat)
    (bound : ∀ s, Bound u (body s) width)
    (ok : Within (fun t => erase (body t)) inv rank post fuel start) :
    Certified u body start post fuel width setupSteps := by
  obtain ⟨o,ho⟩ := preferred_path body fuel start
  refine ⟨⟨o,ho,included false body fuel start (by rw [ho]; exact List.mem_cons_self)⟩,?_⟩
  intro all r
  have paths := exact_paths body inv rank post fuel start ok all r
  refine ⟨paths,fun run => ?_⟩
  have v := sound u body inv rank post width bound fuel start ok all r (paths.mpr run)
  exact ⟨v,Nat.add_le_add_left (Nat.le_trans v.2.2.2 (Nat.mul_le_mul_left width v.2.2.1)) _⟩

def charges (setupSteps : Nat) (o : Outcome) : Nat × Nat :=
  (setupSteps + spent .steps o.events, setupSteps + spent .writes o.events)

elab "readChargesJson " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List (Nat × Nat))) with
  | .ok v => return toExpr v
  | .error e => throwError e

end ORProof.PathExecution
