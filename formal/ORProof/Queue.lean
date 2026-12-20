import ORProof.Frontier

/- Ordered queue machine. All prices are scaled to integers and normalized
   to minimization. The annotations of new boxes are verified separately. -/
namespace ORProof.Queue

abbrev Box := List (Int × Int)

structure Region where
  box : Box
  dual : Int
  empty : Bool
  deriving DecidableEq, Repr

abbrev Best := Option (List Int × Int)

def weight (b : Box) : Nat :=
  b.foldl (fun n p => if p.1 == p.2 then n else n * (p.2 - p.1 + 2).toNat) 1

def rank (q : List Region) : Nat := (q.map (fun r => weight r.box)).sum

def free (b : Box) : List Nat :=
  b.zipIdx.filterMap (fun (p,i) => if p.1 == p.2 then none else some i)

def improves (best : Best) (v : Int) : Bool :=
  match best with
  | none => true
  | some (_,w) => v < w

def lower (q : List Region) (best : Best) : Option Int :=
  q.foldl (fun l r => some (min (l.getD r.dual) r.dual)) (best.map Prod.snd)

def contains (b : Box) (xs : List Int) : Bool :=
  b.length == xs.length && (b.zip xs).all fun (p,x) => decide (p.1 ≤ x ∧ x ≤ p.2)

def live (q : List Region) (xs : List Int) : Bool :=
  q.any fun r => contains r.box xs

inductive Num where
  | lit (v : Int)
  | count | mass | left | width | first | last
  | add (a b : Num) | sub (a b : Num)
  deriving Repr

inductive Guard where
  | closed | found | empty | prunable | bounded
  | lt (a b : Num) | le (a b : Num) | eq (a b : Num)
  | both (a b : Guard) | either (a b : Guard)
  deriving Repr

inductive Op where
  | start (next : Nat)
  | test (g : Guard) (yes no : Nat)
  | loop (g inv : Guard) (r : Num) (yes no : Nat)
  | focus (i : Num) (next : Nat)
  | split (axis : Num) (next : Nat)
  | visit (next : Nat) | prune (next : Nat) | exclude (next : Nat)
  | pause | finish
  deriving Repr

inductive Event where
  | start
  | test (taken : Bool)
  | loop (taken : Bool) (recorded : Nat)
  | focus (i : Nat)
  | split (axis : Nat) (children : List Region) (count mass : Nat)
  | visit (count mass : Nat) | prune (count mass : Nat) | exclude (count mass : Nat)
  | pause | finish
  deriving Repr

structure State where
  pc : Nat
  used : Nat
  queue : List Region
  focus : Option Nat
  best : Best
  previous : Option Int
  stopped : Option Bool
  deriving Repr, DecidableEq

def initial (root : Region) (entry : Nat) : State :=
  ⟨entry,0,[root],none,none,none,none⟩

def State.current (s : State) : Option Region := do
  let i ← s.focus
  s.queue[i]?

def number (s : State) (limit : Nat) : Num → Option Int
  | .lit v => some v
  | .count => some s.queue.length
  | .mass => some (rank s.queue)
  | .left => some (limit - s.used : Nat)
  | .width => do return (free (← s.current).box).length
  | .first => do return ← (free (← s.current).box).head?
  | .last => do return ← (free (← s.current).box).getLast?
  | .add a b => do return (← number s limit a) + (← number s limit b)
  | .sub a b => do return (← number s limit a) - (← number s limit b)

def test (s : State) (limit : Nat) : Guard → Option Bool
  | .closed => some (s.queue.all fun r => !(improves s.best r.dual))
  | .found => some s.best.isSome
  | .empty => do return (← s.current).empty
  | .prunable => do return !(improves s.best (← s.current).dual)
  | .bounded => some true
  | .lt a b => do return (← number s limit a) < (← number s limit b)
  | .le a b => do return (← number s limit a) ≤ (← number s limit b)
  | .eq a b => do return (← number s limit a) == (← number s limit b)
  | .both a b => do if ← test s limit a then test s limit b else return false
  | .either a b => do if ← test s limit a then return true else test s limit b

def replace (s : State) (added : List Region) (count mass next : Nat) : Option State := do
  let i ← s.focus
  guard (i < s.queue.length)
  let q := s.queue.eraseIdx i ++ added
  guard (q.length == count && rank q == mass && mass < rank s.queue)
  return {s with pc := next, queue := q, focus := none}

def step (limit : Nat) (s : State) (op : Op) (e : Event) : Option State := do
  match op, e with
  | .start n, .start =>
    guard (s.used == 1)
    return {s with pc := n}
  | .test g y n, .test b =>
    guard ((← test s limit g) == b)
    return {s with pc := if b then y else n}
  | .loop g inv r y n, .loop b v =>
    guard (← test s limit inv)
    guard ((← test s limit g) == b)
    let z ← number s limit r
    guard (0 ≤ z && v == z.toNat)
    if let some old := s.previous then guard (z < old)
    return {s with pc := if b then y else n, previous := if b then some z else none}
  | .focus a n, .focus i =>
    guard ((← number s limit a) == (i : Int) && i < s.queue.length)
    return {s with pc := n, focus := some i}
  | .split a n, .split i children k w =>
    let parent ← s.current
    guard ((← number s limit a) == (i : Int))
    let (lo,hi) ← parent.box[i]?
    guard (lo < hi)
    let expected := (Frontier.valuesIn lo hi).map (fun v => parent.box.set i (v,v))
    guard (children.map Region.box == expected)
    replace s children k w n
  | .exclude n, .exclude k w =>
    guard (← s.current).empty
    replace s [] k w n
  | .prune n, .prune k w =>
    guard (!(improves s.best (← s.current).dual))
    replace s [] k w n
  | .visit n, .visit k w =>
    let p ← s.current
    guard (free p.box).isEmpty
    let t ← replace s [] k w n
    if !p.empty && improves s.best p.dual then
      return {t with best := some (p.box.map Prod.fst,p.dual)}
    else return t
  | .pause, .pause =>
    guard (!s.queue.isEmpty)
    return {s with stopped := some true}
  | .finish, .finish =>
    guard (← test s limit .closed)
    return {s with stopped := some false}
  | _, _ => none

abbrev Trace := List (Nat × Event)

def run (code : List Op) (limit : Nat) : State → Trace → Option State
  | s, [] => some s
  | s, (pc,e)::es =>
    if s.stopped.isNone && s.pc == pc && s.used < limit then
      match code[pc]? with
      | none => none
      | some op =>
        match step limit {s with used := s.used+1} op e with
        | none => none
        | some t => if t.used == s.used+1 then run code limit t es else none
    else none

theorem clock {code : List Op} {limit : Nat} {s t : State} {es : Trace}
    (init : s.used ≤ limit) (h : run code limit s es = some t) :
    t.used = s.used + es.length ∧ t.used ≤ limit := by
  induction es generalizing s with
  | nil =>
    simp [run] at h
    subst t
    exact ⟨rfl,init⟩
  | cons event es ih =>
    rcases event with ⟨pc,e⟩
    simp only [run] at h
    split at h
    · next ok =>
      simp at ok
      split at h
      · contradiction
      · split at h
        · contradiction
        · next u _ =>
          split at h
          · next eq =>
            simp at eq
            obtain ⟨a,b⟩ := ih (s := u) (by omega) h
            simp only [List.length_cons]
            omega
          · contradiction
    · contradiction

/-- Check that a concrete paused queue carries a feasible incumbent (if any),
    covers every better point, and has a certified normalized lower bound. -/
def Active {X : Type} (root : X → Prop) (coords : X → List Int) (s : State) (x : X) :=
  root x ∧ live s.queue (coords x) = true

theorem pause {X : Type} {c : X → Int} {root : X → Prop}
    {coords : X → List Int} {s : State} {best : Option X} {l : Int}
    (stop : s.stopped = some true)
    (pending : 0 < rank s.queue)
    (point : s.best = best.map (fun p => (coords p,c p)))
    (price : lower s.queue s.best = some l)
    (ok : Frontier.Safe c root (Active root coords s) best)
    (bounds : ∀ x, root x → live s.queue (coords x) = true → l ≤ c x)
    (known : ∀ y, best = some y → l ≤ c y) :
    s.stopped = some true ∧ 0 < rank s.queue ∧
    s.best = best.map (fun p => (coords p,c p)) ∧ lower s.queue s.best = some l ∧
    Frontier.Correct c root True (.partialBound best (Active root coords s) l) := by
  refine ⟨stop, pending, point, price, ?_⟩
  let state : Frontier.State X := ⟨Active root coords s, best, rank s.queue⟩
  exact (Frontier.Stop.pause (s := state) (c := c) (l := l) (bounded := True)
    trivial pending (fun x h => bounds x h.1 h.2) known).sound ok

end ORProof.Queue
