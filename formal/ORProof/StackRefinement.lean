import ORProof.StackPaths
import ORProof.PrefixComparison

namespace ORProof.StackRefinement
open StackMachine StackPaths VectorFold FamilyCost

/- Project only the current frame or final answer. A certificate must work for
   every incoming account with an available compute phase, and must keep that
   phase available. The transitions themselves still use StackPaths.view. -/
abbrev Point := Sum (List Cell) Frame
abbrev Outcome := List Cell → Nat → Prop

def later (q : Outcome) : Outcome := fun y n => ∃ k, n = k+1 ∧ q y k
def either (q r : Outcome) : Outcome := fun y n => q y n ∨ r y n
def endAt (x : List Cell) : Outcome := fun y n => y = x ∧ n = 0

def stateAt (x : Point) (c : Nat) (a : Account) : State :=
  match x with
  | .inl y => {stack := [], cells := c, account := a, answer := some y}
  | .inr f => {stack := [f], cells := c, account := a}

def visible (s : State) : Option Point :=
  if s.phase = 3 ∧ 3 < s.account.phases.length then
    match s.stack, s.answer with
    | [], some y => some (.inl y)
    | [f], none => some (.inr f)
    | _, _ => none
  else none

def edges (p : Program) (f : Frame) (c : Nat) (a : Account) : Option (List (Option Point)) := do
  let .inr es ← view p true (stateAt (.inr f) c a) | none
  return es.map (fun e => visible e.2)

/-- Closure rules out stuck or infinite paths. Equality is extensional in the
    pair (answer, event count), with no assertion about order or multiplicity. -/
def Exact (p : Program) (s : State) (q : Outcome) : Prop :=
  (∃ n, Closed p true n s) ∧ ∀ y k, q y k ↔
    ∃ r, Walk p true s r ∧ y = r.answer ∧ k = r.events.length

def At (p : Program) (x : Point) (q : Outcome) : Prop :=
  ∀ c a, 3 < a.phases.length → Exact p (stateAt x c a) q

variable {p : Program} {s : State} {x : Point} {q r : Outcome}

theorem At.use (h : At p x q) (e : visible s = some x) : Exact p s q := by
  rcases s with ⟨stack,phase,c,a,answer⟩
  simp only [visible] at e
  split at e
  next ok =>
    obtain ⟨rfl,size⟩ := ok
    split at e <;> cases e <;> exact h c a size
  next => contradiction

theorem At.done (p : Program) (y : List Cell) : At p (.inl y) (endAt y) := by
  intro c a _
  have h : view p true (stateAt (.inl y) c a) = some (.inl ⟨[],y,a⟩) := rfl
  refine ⟨⟨1,.done h⟩,?_⟩
  intro z k
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,.done h,rfl,rfl⟩
  · rintro ⟨_,walk,rfl,rfl⟩
    cases walk with
    | done e => rw [h] at e; cases e; exact ⟨rfl,rfl⟩
    | more e => rw [h] at e; cases e

theorem raiseDepth {n m : Nat} (h : Closed p true n s) (le : n ≤ m) : Closed p true m s := by
  induction h generalizing m with
  | done e => cases m with
    | zero => omega
    | succ _ => exact .done e
  | more e live _ ih => cases m with
    | zero => omega
    | succ _ => exact .more e live fun t hit => ih t hit (by omega)

def Group (p : Program) (xs : List Point) (q : Outcome) : Prop :=
  xs ≠ [] ∧ (∀ x ∈ xs, ∃ r, At p x r) ∧
    ∀ y k, q y k ↔ ∃ x ∈ xs, ∃ r, At p x r ∧ r y k

theorem At.unique (h : At p x q) (g : At p x r) (y k) : q y k ↔ r y k :=
  (h 0 {calls := []} (by decide) |>.2 y k).trans (g 0 {calls := []} (by decide) |>.2 y k).symm

theorem single (h : At p x q) : Group p [x] q := by
  refine ⟨by simp,by simpa using (show ∃ r, At p x r from ⟨q,h⟩),?_⟩
  intro y k
  simp only [List.mem_singleton,exists_eq_left]
  exact ⟨fun a => ⟨q,h,a⟩,fun ⟨_,g,b⟩ => (g.unique h y k).mp b⟩

theorem fork {xs : List Point} (h : At p x q) (t : Group p xs r) :
    Group p (x::xs) (either q r) := by
  refine ⟨by simp,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact ⟨q,h⟩
    · exact t.2.1 z m
  · intro y k
    rw [either,t.2.2]
    constructor
    · rintro (a|⟨z,m,v,b⟩)
      · exact ⟨x,by simp,q,h,a⟩
      · exact ⟨z,List.mem_cons_of_mem _ m,v,b⟩
    · rintro ⟨z,m,v,g,b⟩
      rcases List.mem_cons.mp m with rfl|hit
      · exact .inl ((g.unique h y k).mp b)
      · exact .inr ⟨z,hit,v,g,b⟩

theorem uniform {es : List Edge} (h : ∀ e ∈ es, ∃ n, Closed p true n e.2) :
    ∃ n, ∀ e ∈ es, Closed p true n e.2 := by
  induction es with
  | nil => exact ⟨0,by simp⟩
  | cons e es ih =>
    obtain ⟨n,base⟩ := h e (by simp)
    obtain ⟨m,tail⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨max n m,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|hit
    · exact raiseDepth base (by omega)
    · exact raiseDepth (tail _ hit) (by omega)

def Moves (p : Program) (f : Frame) (xs : List Point) : Prop :=
  ∀ c a, 3 < a.phases.length → edges p f c a = some (xs.map some)

/-- A nonempty list of successors accounts for every actual outgoing edge. -/
theorem move {f : Frame} {xs : List Point} (step : Moves p f xs)
    (children : Group p xs q) : At p (.inr f) (later q) := by
  intro c a ha
  have seen := step c a ha
  cases v : view p true (stateAt (.inr f) c a) with
  | none => simp [edges,v] at seen
  | some node => cases node with
    | inl y => simp [edges,v] at seen
    | inr es =>
      simp [edges,v] at seen
      have live : es ≠ [] := by
        intro h
        subst es
        exact children.1 (by simpa using seen.symm)
      have hits (x : Point) : x ∈ xs ↔ ∃ e ∈ es, visible e.2 = some x := by
        have eq := congrArg (fun l => some x ∈ l) seen
        simpa [List.mem_map] using eq.symm
      have proj (e : Edge) (he : e ∈ es) : ∃ x ∈ xs, visible e.2 = some x := by
        have h := List.mem_map_of_mem (f := fun e : Edge => visible e.2) he
        rw [seen] at h
        obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
        exact ⟨x,hx,eq.symm⟩
      obtain ⟨n,depth⟩ := uniform (p := p) (es := es) (by
        intro e he
        obtain ⟨x,hx,eq⟩ := proj e he
        obtain ⟨_,ok⟩ := children.2.1 x hx
        exact (ok.use eq).1)
      refine ⟨⟨n+1,.more v live depth⟩,?_⟩
      intro y k
      constructor
      · rintro ⟨m,rfl,h⟩
        obtain ⟨x,hx,r,ok,valid⟩ := (children.2.2 _ _).mp h
        obtain ⟨⟨mark,t⟩,hit,eq⟩ := (hits x).mp hx
        obtain ⟨u,walk,rfl,rfl⟩ := ((ok.use eq).2 _ _).mp valid
        exact ⟨_,.more v hit walk,rfl,rfl⟩
      · rintro ⟨_,walk,rfl,rfl⟩
        cases walk with
        | done e => rw [v] at e; cases e
        | @more _ _ mark t u e hit walk =>
          rw [v] at e
          cases e
          obtain ⟨x,hx,eq⟩ := proj (mark,t) hit
          obtain ⟨r,ok⟩ := children.2.1 x hx
          exact ⟨u.events.length,rfl,(children.2.2 _ _).mpr
            ⟨x,hx,r,ok,((ok.use eq).2 _ _).mpr ⟨u,walk,rfl,rfl⟩⟩⟩

theorem one {f : Frame} (step : Moves p f [x]) (h : At p x q) :
    At p (.inr f) (later q) := move step (single h)

@[simp] theorem mc (g : Counts → Counts) (w : Work) : modifyCounts g w =
    some ((),{w with counts := g w.counts}) := rfl
@[simp] theorem ce (g : Event → Event) (w : Work) : changeEvent g w =
    some ((),{w with event := g w.event}) := rfl

variable {A K : Type}

def delay : Nat → Outcome → Outcome
  | 0, q => q
  | n+1, q => later (delay n q)

theorem delay_iff (n : Nat) (q : Outcome) (y k) :
    delay n q y k ↔ ∃ b, q y b ∧ k = n+b := by
  induction n generalizing k with
  | zero => simp [delay]
  | succ n ih =>
    rw [delay,later]
    constructor
    · rintro ⟨a,rfl,h⟩
      obtain ⟨b,hb,rfl⟩ := (ih a).mp h
      exact ⟨b,hb,by omega⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨n+b,by omega,(ih _).mpr ⟨b,hb,rfl⟩⟩

/-- Compose one extracted round with a continuation for the remaining items. -/
def follow (next : A → Int → Outcome) : Round A → Outcome
  | .done t x => next t x
  | .stuck => fun _ _ => False
  | .tick r => later (follow next r)
  | .test b l r => if b then follow next l else follow next r
  | .both l r => either (follow next l) (follow next r)

theorem follow_iff (next : A → Int → Outcome) (r : Round A) (y k) :
    follow next r y k ↔ ∃ t x a b, r.emits t x a ∧ next t x y b ∧ k = a+b := by
  induction r generalizing k with
  | done t x =>
    constructor
    · exact fun h => ⟨t,x,0,k,⟨rfl,rfl,rfl⟩,h,by omega⟩
    · rintro ⟨_,_,_,b,⟨rfl,rfl,rfl⟩,h,rfl⟩
      simpa using h
  | stuck => simp [follow,Round.emits]
  | tick r ih =>
    rw [follow,later]
    constructor
    · rintro ⟨n,rfl,h⟩
      obtain ⟨t,x,a,b,e,v,rfl⟩ := (ih n).mp h
      exact ⟨t,x,a+1,b,⟨a,rfl,e⟩,v,by omega⟩
    · rintro ⟨t,x,_,b,⟨a,rfl,e⟩,v,rfl⟩
      exact ⟨a+b,by omega,(ih _).mpr ⟨t,x,a,b,e,v,rfl⟩⟩
  | test g _ _ il ir =>
    cases g <;> simp only [follow, Round.emits, Bool.false_eq_true, ↓reduceIte,il,ir]
  | both _ _ il ir =>
    simp only [follow,either,il,ir,Round.emits,or_and_right,exists_or]

def outputs (m : Model A K) (c : Code (Model.Site A) Cell) : Outcome :=
  fun y k => ∃ z, y = [z] ∧ Runs m.body c z k

def site (m : Model A K) (i : Nat) (s : A) (xs : Cell) : Outcome :=
  outputs m (m.body (i,s,xs))

variable (m : Model A K)

theorem enter : outputs m m.start = delay m.setup
    (site m 0 m.seed (List.replicate m.n m.initial)) := by
  funext y k
  apply propext
  simp only [delay_iff,site,outputs,Model.start,Model.ticks_iff]
  constructor
  · rintro ⟨z,rfl,b,h,e⟩
    exact ⟨b,⟨z,rfl,h⟩,e⟩
  · rintro ⟨b,⟨z,rfl,h⟩,e⟩
    exact ⟨z,rfl,b,h,e⟩

theorem leave (s : A) (xs : Cell) (h : m.exit s) :
    site m m.n s xs = later (delay m.finish (endAt [xs])) := by
  funext y k
  apply propext
  simp [site,outputs,Model.exit_iff,h,later,delay_iff,endAt]
  constructor
  · rintro ⟨_,rfl,rfl,rfl⟩
    exact ⟨m.finish,rfl,0,⟨rfl,rfl⟩,rfl⟩
  · rintro ⟨_,rfl,_,⟨rfl,rfl⟩,rfl⟩
    exact ⟨_,rfl,rfl,rfl⟩

theorem unroll {i : Nat} (hi : i < m.n) (s : A) (xs : Cell) :
    site m i s xs = later (follow (fun t x => site m (i+1) t (xs.set i x)) (m.step i s)) := by
  funext y k
  apply propext
  simp only [site,outputs,m.step_iff hi,later,follow_iff]
  constructor
  · rintro ⟨z,rfl,t,x,a,b,e,h,rfl⟩
    exact ⟨a+b,rfl,t,x,a,b,e,⟨z,rfl,h⟩,rfl⟩
  · rintro ⟨_,rfl,t,x,a,b,e,⟨z,rfl,h⟩,rfl⟩
    exact ⟨z,rfl,t,x,a,b,e,h,rfl⟩

def Aligned (p : Program) (m : Model A K) : Prop :=
  ∃ s, start p = some s ∧ Exact p s (outputs m m.start)

theorem beginAt (f : Frame) (a : Account)
    (init : start p = some (stateAt (.inr f) 0 a)) (size : 3 < a.phases.length)
    (h : At p (.inr f) (delay m.setup (site m 0 m.seed (List.replicate m.n m.initial)))) :
    Aligned p m := by
  refine ⟨_,init,?_⟩
  rw [enter]
  exact h 0 a size

theorem transfer (h : Aligned p m) {s : State} (start : StackMachine.start p = some s)
    {r : Path} (walk : Walk p true s r) :
    ∃ z, r.answer = [z] ∧ Runs m.body m.start z r.events.length := by
  obtain ⟨_,e,_,iff⟩ := h
  rw [start] at e
  cases e
  exact (iff _ _).mpr ⟨r,walk,rfl,rfl⟩

end ORProof.StackRefinement
