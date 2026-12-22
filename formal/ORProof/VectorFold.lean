import ORProof.FamilyCost

/- Prefix certificates for variable-length vectors. The local program never reads the
   output, so a skipped write retains its initial value at the current position. -/
namespace ORProof.VectorFold

open FamilyCost

theorem readNat {xs : List Int} {i : Nat} (hi : i < xs.length)
    (h : xs.all (fun x => decide (0 ≤ x)) = true) : 0 ≤ xs.getD i 0 := by
  have := List.all_eq_true.mp h xs[i] (List.getElem_mem hi)
  simpa [List.getD, hi] using this

abbrev Column := Nat → Int → Int

def sum (f : Column) (xs : List Int) : Nat → Int
  | 0 => 0
  | i+1 => sum f xs i + f i (xs.getD i 0)

theorem unchanged (f : Column) (xs : List Int) (x : Int) {i j : Nat} (h : j ≤ i) :
    sum f (xs.set i x) j = sum f xs j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ne : i ≠ j := by omega
    simp [sum, ih (by omega), List.getD, List.getElem?_set, ne]

theorem advance (f : Column) (xs : List Int) (x : Int) {i : Nat} (h : i < xs.length) :
    sum f (xs.set i x) (i+1) = sum f xs i + f i x := by
  rw [sum, unchanged f xs x (Nat.le_refl i)]
  simp [List.getD, List.getElem?_set, h]

inductive Round (A : Type) where
  | done (s : A) (x : Int)
  | stuck
  | tick (next : Round A)
  | test (b : Bool) (l r : Round A)
  | both (l r : Round A)

variable {A K : Type}

def Round.safe (post : A → Int → Prop) : Round A → Nat → Prop
  | .done s x, _ => post s x
  | .stuck, _ => False
  | .tick next, b => 0 < b ∧ safe post next (b-1)
  | .test g l r, b => (g → safe post l b) ∧ (¬g → safe post r b)
  | .both l r, b => safe post l b ∧ safe post r b

def Round.lower {S R : Type} (k : A → Int → Code S R) : Round A → Code S R
  | .done s x => k s x
  | .stuck => .stuck
  | .tick next => .tick (lower k next)
  | .test g l r => .test g (lower k l) (lower k r)
  | .both l r => .both (lower k l) (lower k r)

theorem extendRound {S R : Type} {spec : Spec S R} {parent left : Int} {post : R → Prop}
    {ok : A → Int → Prop} {k : A → Int → Code S R} {t : Round A} {b : Nat}
    (valid : t.safe ok b)
    (next : ∀ s x, ok s x → ∀ rest : Int, left ≤ rest → wp spec parent post (k s x) rest)
    (rem : Int) (h : left + b ≤ rem) : wp spec parent post (t.lower k) rem := by
  induction t generalizing b rem with
  | done s x => exact next s x valid rem (by omega)
  | stuck => exact False.elim valid
  | tick t ih =>
    rw [Round.safe] at valid
    exact ih valid.2 _ (by omega)
  | test g l r il ir =>
    rw [Round.safe] at valid
    exact ⟨fun e => il (valid.1 e) rem h, fun e => ir (valid.2 e) rem h⟩
  | both l r il ir =>
    rw [Round.safe] at valid
    exact ⟨il valid.1 rem h, ir valid.2 rem h⟩

structure Model (A K : Type) where
  n : Nat
  seed : A
  initial : Int
  step : Nat → A → Round A
  inv : Nat → A → Prop
  exit : A → Bool
  domain : Int → Prop
  contribution : K → Column
  limit : K → Int
  used : A → K → Int
  maximize : Bool
  optimize : Bool
  score : Column
  setup : Nat
  perItem : Nat
  finish : Nat

namespace Model

variable (m : Model A K)

def better (a b : Int) : Prop := if m.maximize then b ≤ a else a ≤ b

def localPost (i : Nat) (s t : A) (x : Int) : Prop :=
  m.inv (i+1) t ∧ m.domain x ∧
  (∀ r, m.used t r = m.used s r + m.contribution r i x) ∧
  (m.optimize → ∀ y, m.domain y → m.better (m.score i x) (m.score i y))

structure Laws : Prop where
  start : m.inv 0 m.seed
  empty : ∀ r, m.used m.seed r = 0
  preserve : ∀ i s, i < m.n → m.inv i s → (m.step i s).safe (m.localPost i s) m.perItem
  close : ∀ s, m.inv m.n s → m.exit s ∧ ∀ r, m.used s r ≤ m.limit r

def allowed (i : Nat) (xs : List Int) : Prop := ∀ j, j < i → m.domain (xs.getD j 0)

def feasible (xs : List Int) : Prop :=
  xs.length = m.n ∧ m.allowed m.n xs ∧ ∀ r, sum (m.contribution r) xs m.n ≤ m.limit r

def result (xs : List Int) : Prop :=
  m.feasible xs ∧ (m.optimize → ∀ ys, m.feasible ys →
    m.better (sum m.score xs m.n) (sum m.score ys m.n))

structure Prefix (i : Nat) (s : A) (xs : List Int) : Prop where
  pos : i ≤ m.n
  size : xs.length = m.n
  inv : m.inv i s
  allowed : m.allowed i xs
  totals : ∀ r, m.used s r = sum (m.contribution r) xs i
  best : m.optimize → ∀ ys, m.feasible ys → m.better (sum m.score xs i) (sum m.score ys i)

theorem write {i s xs t x} (old : m.Prefix i s xs) (h : i < m.n) (step : m.localPost i s t x) :
    m.Prefix (i+1) t (xs.set i x) := by
  have hi : i < xs.length := by rw [old.size]; exact h
  obtain ⟨inv,dom,acc,best⟩ := step
  refine ⟨h, by simp [old.size], inv, ?_, ?_, ?_⟩
  · intro j hj
    by_cases e : i = j
    · subst j; simpa [List.getD, List.getElem?_set, hi] using dom
    · simpa [List.getD, List.getElem?_set, e] using old.allowed j (by omega)
  · intro r
    rw [advance _ _ _ hi, acc, old.totals]
  · intro opt ys good
    rw [advance _ _ _ hi, sum]
    have a := old.best opt ys good
    have b := best opt _ (good.2.1 i h)
    cases he : m.maximize <;> simp [better,he] at * <;> omega

abbrev Site (A : Type) := Nat × A × List Int

def ticks {S R : Type} : Nat → Code S R → Code S R
  | 0, c => c
  | n+1,c => .tick (ticks n c)

theorem ticks_wp {S R : Type} (a : Spec S R) (p : Int) (q : R → Prop) (c : Code S R)
    (n : Nat) (b : Int) :
    wp a p q (ticks n c) b ↔ wp a p q c (b-n) := by
  induction n generalizing b with
  | zero => simp [ticks]
  | succ n ih =>
    rw [ticks, wp, ih]
    rw [show b - 1 - ↑n = b - ↑(n+1) by omega]

def body (v : Site A) : Code (Site A) (List Int) :=
  let (i,s,xs) := v
  .tick (if i < m.n then
    (m.step i s).lower (fun t x => .invoke (i+1,t,xs.set i x) .done)
    else .test (m.exit s) (ticks m.finish (.done xs)) .stuck)

def cost (i : Nat) : Nat := (m.n-i)*(m.perItem+1) + 1 + m.finish

def spec : Spec (Site A) (List Int) :=
  ⟨fun (i,s,xs) => m.Prefix i s xs, fun _ => m.result, fun v => m.cost v.1⟩

theorem obligations (laws : m.Laws) : Obligations m.body m.spec := by
  rintro ⟨i,s,xs⟩ (old : m.Prefix i s xs)
  change 0 ≤ (m.cost i : Int) ∧ wp m.spec (m.cost i) m.result (m.body (i,s,xs)) (m.cost i)
  refine ⟨by omega, ?_⟩
  simp only [body,wp]
  split
  next h =>
    have spend : m.cost i = m.cost (i+1) + m.perItem + 1 := by
      unfold cost
      rw [show m.n-i = m.n-(i+1)+1 by omega, Nat.succ_mul]
      omega
    apply extendRound (left := (m.cost (i+1) : Int)) (laws.preserve i s h old.inv)
    · intro t x valid rest enough
      change m.Prefix (i+1) t (xs.set i x) ∧ (m.cost (i+1) : Int) < (m.cost i : Int) ∧
        ∀ y, m.result y → m.result y ∧ 0 ≤ rest - (m.cost (i+1) : Int)
      exact ⟨m.write old h valid, by omega, fun y hy => ⟨hy, by omega⟩⟩
    · omega
  next h =>
    have pos := old.pos
    have e : i = m.n := by omega
    subst i
    obtain ⟨exit,acc⟩ := laws.close s old.inv
    have good : m.feasible xs := ⟨old.size,old.allowed,fun r => by rw [← old.totals]; exact acc r⟩
    simp only [wp,exit, ticks_wp, cost, Nat.sub_self, Nat.zero_mul, true_implies, not_true_eq_false,
               false_implies, and_true]
    exact ⟨⟨good,old.best⟩,by omega⟩

def initialSite : Site A := (0,m.seed,List.replicate m.n m.initial)
def start : Code (Site A) (List Int) := ticks m.setup (m.body m.initialSite)
def bound : Nat := m.setup + m.cost 0

theorem sound (laws : m.Laws) :
    Total m.body m.start ∧ (∃ y n, Runs m.body m.start y n) ∧
    ∀ y n, Runs m.body m.start y n → m.result y ∧ n ≤ m.bound := by
  have first : m.Prefix 0 m.seed (List.replicate m.n m.initial) := by
    refine ⟨by omega, by simp, laws.start, ?_, laws.empty, ?_⟩
    · intro i hi; omega
    · intro _ _ _; simp [better,sum]
  have atHead := (m.obligations laws m.initialSite first).2
  have ok : wp m.spec (m.cost 0) m.result m.start m.bound := by
    rw [start,ticks_wp,bound]
    rw [show ((↑(m.setup + m.cost 0) : Int) - ↑m.setup) = ↑(m.cost 0) by omega]
    exact atHead
  have calls : ∀ u, m.spec.pre u → m.spec.budget u < (m.cost 0 : Int) →
      Valid m.body (m.spec.post u) (m.spec.budget u) (m.body u) :=
    fun u h _ => FamilyCost.sound (m.obligations laws) u h
  obtain ⟨total,runs⟩ := segment calls ok
  exact ⟨total, progress total, fun y n run => ⟨(runs y n run).1,by have := (runs y n run).2; omega⟩⟩

end Model
end ORProof.VectorFold
