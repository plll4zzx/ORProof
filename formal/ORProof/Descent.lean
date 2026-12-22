import ORProof.Reversal

/- Best strict improvement on a fixed ordered neighborhood. A round commits
   only after the entire neighborhood has been priced. -/
namespace ORProof.Descent

structure Plan (X A : Type) where
  feasible : X → Prop
  cost : X → Int
  actions : List A
  move : X → A → X
  preserves : ∀ x, feasible x → ∀ a ∈ actions, feasible (move x a)
  floor : ∀ x, feasible x → 0 ≤ cost x

structure Result (X A : Type) where
  point : X
  moves : List A
  closed : Bool
  deriving DecidableEq

namespace Plan
variable {X A : Type} (p : Plan X A)

def price (x : X) : Option A → Int
  | none => p.cost x
  | some a => p.cost (p.move x a)

/-- Keep the earliest action on ties, but never take a neutral step. -/
def pick (x : X) : List A → Option A
  | [] => none
  | a::as =>
    let rest := pick x as
    if p.cost (p.move x a) < p.cost x ∧ p.cost (p.move x a) ≤ p.price x rest
    then some a else rest

theorem best (x : X) (as : List A) :
    (∀ a ∈ as, p.price x (p.pick x as) ≤ p.cost (p.move x a)) ∧
    (∀ a, p.pick x as = some a → a ∈ as ∧ p.cost (p.move x a) < p.cost x) := by
  induction as with
  | nil => simp [pick]
  | cons a as ih =>
    have bound : p.price x (p.pick x as) ≤ p.cost x := by
      cases e : p.pick x as with
      | none => exact Int.le_refl _
      | some b => exact Int.le_of_lt (ih.2 b e).2
    simp only [pick]
    split
    · next h =>
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | mem
        · exact Int.le_refl _
        · exact Int.le_trans h.2 (ih.1 b mem)
      · intro b eq
        cases eq
        exact ⟨List.mem_cons_self,h.1⟩
    · constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | mem
        · omega
        · exact ih.1 b mem
      · intro b eq
        exact ⟨List.mem_cons_of_mem _ (ih.2 b eq).1,(ih.2 b eq).2⟩

def run : Nat → X → Result X A
  | 0, x => ⟨x, [], false⟩
  | k+1, x =>
    match p.pick x p.actions with
    | none => ⟨x, [], true⟩
    | some a =>
      let r := run k (p.move x a)
      {r with moves := a :: r.moves}

def minimum (x : X) := ∀ a ∈ p.actions, p.cost x ≤ p.cost (p.move x a)

structure Guarantees (x : X) (k : Nat) (r : Result X A) : Prop where
  valid : p.feasible r.point
  descent : p.cost r.point + (r.moves.length : Int) ≤ p.cost x
  stopped : r.closed = true → p.minimum r.point ∧ r.moves.length < k
  paused : r.closed = false → r.moves.length = k

theorem correct (k : Nat) (x : X) (hx : p.feasible x) :
    p.Guarantees x k (p.run k x) := by
  induction k generalizing x with
  | zero => exact ⟨hx,by simp [run],by simp [run],by simp [run]⟩
  | succ k ih =>
    rw [run]
    split
    · next h =>
      have best := (p.best x p.actions).1
      rw [h] at best
      exact ⟨hx,by simp,fun _ => ⟨best,Nat.zero_lt_succ _⟩,by simp⟩
    · next a h =>
      obtain ⟨mem,lt⟩ := (p.best x p.actions).2 a h
      have tail := ih _ (p.preserves x hx a mem)
      refine ⟨tail.valid,?_,?_,?_⟩
      · have := tail.descent
        simp only [List.length_cons]
        omega
      · intro done
        obtain ⟨ok,len⟩ := tail.stopped done
        exact ⟨ok,Nat.succ_lt_succ len⟩
      · intro paused
        exact congrArg Nat.succ (tail.paused paused)

/-- The last complete scan, including an empty neighborhood, needs one round. -/
theorem terminates (k : Nat) (x : X) (hx : p.feasible x) (enough : (p.cost x).toNat < k) :
    (p.run k x).closed = true ∧ p.minimum (p.run k x).point := by
  have result := p.correct k x hx
  have done : (p.run k x).closed = true := by
    cases h : (p.run k x).closed with
    | true => rfl
    | false =>
      have := result.paused h
      have := result.descent
      have := p.floor _ result.valid
      omega
  exact ⟨done,(result.stopped done).1⟩

def rounds (budget : Nat) := if p.actions.length = 0 then 1 else budget / p.actions.length

def lastScan (budget : Nat) (r : Result X A) :=
  if r.closed then p.actions else p.actions.take (budget % p.actions.length)

def charged (budget : Nat) (r : Result X A) :=
  r.moves.length * p.actions.length + (p.lastScan budget r).length

theorem exhausted (b : Nat) (x : X) (hx : p.feasible x)
    (pause : (p.run (p.rounds b) x).closed = false) :
    p.charged b (p.run (p.rounds b) x) = b ∧
    (p.lastScan b (p.run (p.rounds b) x)).length < p.actions.length := by
  have count := (p.correct _ x hx).paused pause
  have pos : 0 < p.actions.length := by
    apply Nat.pos_of_ne_zero
    intro empty
    have nil := List.length_eq_zero_iff.mp empty
    simp [rounds,nil,run,pick] at pause
  have lt := Nat.mod_lt b pos
  simp only [charged,lastScan,pause,count,Bool.false_eq_true,
    if_false,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  exact ⟨by rw [rounds,if_neg (Nat.ne_of_gt pos),Nat.mul_comm,Nat.add_comm,Nat.mod_add_div],lt⟩

theorem within (b : Nat) (x : X) (hx : p.feasible x) :
    p.charged b (p.run (p.rounds b) x) ≤ b := by
  cases done : (p.run (p.rounds b) x).closed with
  | false => exact Nat.le_of_eq (p.exhausted b x hx done).1
  | true =>
    have count := ((p.correct _ x hx).stopped done).2
    simp only [charged,lastScan,done,if_true,← Nat.succ_mul]
    by_cases empty : p.actions.length = 0
    · simp [empty]
    · have eq : p.rounds b = b / p.actions.length := if_neg empty
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_of_lt_of_eq count eq)

theorem sufficient (b : Nat) (x : X) (hx : p.feasible x)
    (enough : ((p.cost x).toNat + 1) * p.actions.length ≤ b) :
    (p.run (p.rounds b) x).closed = true ∧ p.minimum (p.run (p.rounds b) x).point := by
  unfold rounds
  split
  · next empty =>
    have nil := List.length_eq_zero_iff.mp empty
    simp [run,nil,pick,minimum]
  · next pos => exact p.terminates _ _ hx ((Nat.le_div_iff_mul_le (by omega)).mpr enough)

end Plan
end ORProof.Descent

namespace ORProof.Reversal
open Descent

def moves (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (((List.range n).filter fun j => decide
      (1 ≤ i ∧ i < j ∧ ¬(i = 1 ∧ j+1 = n))).map fun j => (i,j))

theorem moves_iff {n i j : Nat} : (i,j) ∈ moves n ↔ allowed n i j := by
  simp [moves,allowed]
  omega

def plan (d : Distance) (n : Nat) (nonnegative : ∀ i j, 0 ≤ d i j) :
    Plan (List Nat) (Nat × Nat) where
  feasible := tour n
  cost := cost d
  actions := moves n
  move x a := flip x a.1 a.2
  preserves := fun _ hx _ ha => preservesTour hx (moves_iff.mp ha)
  floor := fun x _ => walkNonnegative d nonnegative 0 0 x.tail

theorem optimal_iff {d : Distance} {n : Nat} {h : ∀ i j, 0 ≤ d i j} {x : List Nat} :
    (plan d n h).minimum x ↔ localMin d n x := by
  constructor
  · intro best i j ok
    exact best (i.val,j.val) (moves_iff.mpr ok)
  · intro best a ha
    have ok := moves_iff.mp ha
    exact best ⟨a.1,by unfold allowed at ok; omega⟩ ⟨a.2,ok.2.2.1⟩ ok

/-- A pause preserves feasibility and cost. Only the full last scan closes the neighborhood. -/
theorem contract (d : Distance) (n : Nat) (h : ∀ i j, 0 ≤ d i j) (b : Nat) (x : List Nat)
    (hx : tour n x) :
    let p := plan d n h
    let r := p.run (p.rounds b) x
    tour n r.point ∧ cost d r.point + (r.moves.length : Int) ≤ cost d x ∧ p.charged b r ≤ b ∧
    (r.closed = true → localMin d n r.point) ∧
    (r.closed = false → r.moves.length = p.rounds b) ∧
    (((cost d x).toNat + 1) * (moves n).length ≤ b → r.closed = true) := by
  intro p r
  have result := p.correct (p.rounds b) x hx
  exact ⟨result.valid,result.descent,p.within b x hx,
    fun done => optimal_iff.mp (result.stopped done).1,result.paused,
    fun enough => (p.sufficient b x hx enough).1⟩

end ORProof.Reversal
