import ORProof.Descent

namespace ORProof.Descent.Plan
variable {X A : Type} (p : Plan X A)

/-- Keep the objective and move semantics, change the ordered search domain. -/
def revise (xs : List A) (sub : xs ⊆ p.actions) : Plan X A where
  feasible := p.feasible
  cost := p.cost
  move := p.move
  actions := xs
  preserves := fun x h a ha => p.preserves x h a (sub ha)
  floor := p.floor

def clear (x : X) (xs : List A) := ∀ a ∈ xs, p.cost x ≤ p.cost (p.move x a)

theorem nonworse (x : X) (xs : List A) : p.price x (p.pick x xs) ≤ p.cost x := by
  cases e : p.pick x xs with
  | none => exact Int.le_refl _
  | some a => exact Int.le_of_lt ((p.best x xs).2 a e).2

/-- The relative order may change the winner on ties. At a fixed center
    deleting candidates cannot improve the best price. -/
theorem priceOrder (x : X) (xs ys : List A) (sub : xs ⊆ ys) :
    p.price x (p.pick x ys) ≤ p.price x (p.pick x xs) ∧
    ((∀ a, p.pick x ys = some a → a ∈ xs) →
      p.price x (p.pick x ys) = p.price x (p.pick x xs)) := by
  have le : p.price x (p.pick x ys) ≤ p.price x (p.pick x xs) := by
    cases h : p.pick x xs with
    | none => exact p.nonworse x ys
    | some a => exact (p.best x ys).1 a (sub ((p.best x xs).2 a h).1)
  refine ⟨le,fun kept => Int.le_antisymm le ?_⟩
  cases h : p.pick x ys with
  | none => exact p.nonworse x xs
  | some a => exact (p.best x xs).1 a (kept a h)

theorem samePick (xs : List A) (sub : xs ⊆ p.actions) (x : X) (as : List A) :
    (p.revise xs sub).pick x as = p.pick x as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [pick,ih]
    cases p.pick x as <;> rfl

theorem noImprovement (x : X) (xs : List A) : p.pick x xs = none ↔ p.clear x xs := by
  constructor
  · intro h
    have best := (p.best x xs).1
    rw [h] at best
    exact best
  · intro h
    cases e : p.pick x xs with
    | none => rfl
    | some a =>
      obtain ⟨mem,lt⟩ := (p.best x xs).2 a e
      exact False.elim (Int.not_le.mpr lt (h a mem))

/-- The inherited comparisons are valid at this very center only. -/
theorem remaining (x : X) (xs : List A) (known : p.clear x xs) :
    p.minimum x ↔ ∀ a ∈ p.actions, a ∉ xs → p.cost x ≤ p.cost (p.move x a) := by
  constructor
  · exact fun h a ha _ => h a ha
  · intro h a ha
    by_cases mem : a ∈ xs
    · exact known a mem
    · exact h a ha mem

def missing [DecidableEq A] (seen : List A) := p.actions.filter fun a => decide (a ∉ seen)

theorem residualIff [DecidableEq A] (x : X) (seen : List A) (clear : p.clear x seen) :
    p.minimum x ↔ p.clear x (p.missing seen) := by
  rw [p.remaining x seen clear]
  simp [Plan.clear,missing]

theorem lastSubset (b : Nat) (r : Result X A) : p.lastScan b r ⊆ p.actions := by
  unfold lastScan
  split
  · exact List.Subset.refl _
  · exact List.take_subset _ _

/-- Each charged row is tied to its own center, action and *absolute* price. -/
def readings (x : X) (xs : List A) : X × List (A × Int) :=
  (x, xs.map fun a => (a, p.cost (p.move x a)))

def history : X → List A → List (X × List (A × Int))
  | _, [] => []
  | x, a::as => p.readings x p.actions :: history (p.move x a) as

def record (x : X) (b : Nat) (r : Result X A) :=
  p.history x r.moves ++ [p.readings r.point (p.lastScan b r)]

def entries : List (X × List (A × Int)) → Nat
  | [] => 0
  | row::rows => row.2.length + entries rows

theorem recorded (x : X) (b : Nat) (r : Result X A) :
    entries (p.record x b r) = p.charged b r := by
  unfold record charged
  generalize r.moves = ms
  induction ms generalizing x with
  | nil => simp [history,entries,readings]
  | cons a as ih =>
    simp only [history,List.cons_append,entries,List.length_cons,Nat.succ_mul]
    rw [ih]
    simp [readings]
    omega


def prepend (ms : List A) (r : Result X A) : Result X A :=
  {r with moves := ms ++ r.moves}

/-- A committed prefix is independent of the number of *later* rounds.
    A partial scan is deliberately outside this certificate. -/
structure Committed (x y : X) (ms : List A) (rows : List (X × List (A × Int))) : Prop where
  resume : ∀ k, p.run (ms.length + k) x = prepend ms (p.run k y)
  readings : ∀ tail, p.history x (ms ++ tail) = rows ++ p.history y tail

theorem beginRun (x : X) : p.Committed x x [] [] := by
  constructor <;> simp [prepend]

theorem commit {x y z : X} {ms : List A} {rows : List (X × List (A × Int))}
    {a : A} {row : X × List (A × Int)}
    (prev : p.Committed x y ms rows) (chosen : p.pick y p.actions = some a)
    (next : p.move y a = z) (read : p.readings y p.actions = row) :
    p.Committed x z (ms ++ [a]) (rows ++ [row]) := by
  subst z row
  constructor
  · intro k
    rw [List.length_append,Nat.add_assoc,prev.resume]
    simp only [List.length_singleton,Nat.add_comm 1 k,run,chosen,prepend,List.append_assoc,
      List.singleton_append]
  · intro tail
    rw [List.append_assoc,prev.readings,List.append_assoc]
    simp [history]

theorem finish {x y : X} {ms : List A} {rows : List (X × List (A × Int))}
    {b k : Nat} {closed : Bool}
    (prev : p.Committed x y ms rows) (len : p.rounds b = ms.length + k)
    (last : (k = 0 ∧ closed = false) ∨ (0 < k ∧ closed = true ∧ p.pick y p.actions = none)) :
    p.run (p.rounds b) x = ⟨y,ms,closed⟩ ∧
    p.record x b ⟨y,ms,closed⟩ = rows ++ [p.readings y (p.lastScan b ⟨y,ms,closed⟩)] := by
  constructor
  · rw [len,prev.resume]
    rcases last with ⟨rfl,rfl⟩ | ⟨pos,rfl,none⟩
    · simp [run,prepend]
    · cases k with
      | zero => contradiction
      | succ k => simp [run,none,prepend]
  · have eq := prev.readings []
    simp [history] at eq
    simp [record,eq]

structure Revision (xs : List A) (sub : xs ⊆ p.actions) (x : X) (b : Nat)
    (r : Result X A) : Prop where
  valid : p.feasible r.point
  descent : p.cost r.point + (r.moves.length : Int) ≤ p.cost x
  within : (p.revise xs sub).charged b r ≤ b
  done : r.closed = true → (p.revise xs sub).minimum r.point
  pause : r.closed = false → r.moves.length = (p.revise xs sub).rounds b ∧
    (p.revise xs sub).charged b r = b ∧ ((p.revise xs sub).lastScan b r).length < xs.length
  enough : ((p.cost x).toNat + 1) * xs.length ≤ b → r.closed = true
  transfer : p.minimum r.point → (p.revise xs sub).minimum r.point
  residual : (p.revise xs sub).minimum r.point →
    (p.minimum r.point ↔ ∀ a ∈ p.actions, a ∉ xs → p.cost r.point ≤ p.cost (p.move r.point a))
  unseen : (p.revise xs sub).pick r.point ((p.revise xs sub).lastScan b r) = none →
    (p.minimum r.point ↔ ∀ a ∈ p.actions, a ∉ (p.revise xs sub).lastScan b r →
      p.cost r.point ≤ p.cost (p.move r.point a))
  witness : ∀ a, (p.revise xs sub).pick r.point ((p.revise xs sub).lastScan b r) = some a →
    p.cost (p.move r.point a) < p.cost r.point ∧ ¬ (p.revise xs sub).minimum r.point ∧ ¬ p.minimum r.point

theorem revision (xs : List A) (sub : xs ⊆ p.actions) (x : X) (b : Nat) (hx : p.feasible x) :
    let q := p.revise xs sub
    p.Revision xs sub x b (q.run (q.rounds b) x) := by
  intro q
  let r := q.run (q.rounds b) x
  have good := q.correct (q.rounds b) x hx
  have transfer : p.minimum r.point → q.minimum r.point := fun h a ha => h a (sub ha)
  refine ⟨good.valid,good.descent,q.within b x hx,fun h => (good.stopped h).1,
    fun h => ⟨good.paused h,q.exhausted b x hx h⟩,fun h => (q.sufficient b x hx h).1,
    transfer,fun h => p.remaining r.point xs h,?_,?_⟩
  · exact fun h => p.remaining r.point _ ((q.noImprovement _ _).mp h)
  · intro a h
    obtain ⟨mem,lt⟩ := (q.best _ _).2 a h
    have bad : ¬q.minimum r.point := fun localMin =>
      Int.not_le.mpr lt (localMin a (q.lastSubset b r mem))
    exact ⟨lt,bad,fun h => bad (transfer h)⟩

end ORProof.Descent.Plan
