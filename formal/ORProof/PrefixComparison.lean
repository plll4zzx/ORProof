import ORProof.VectorFold

namespace ORProof.VectorFold
open FamilyCost

/-- A maximum has a default only for the empty vector. -/
def peak (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | k+1 => max (peak f k) (f (k+1))

def maximum (n : Nat) (f : Nat → Int) (empty : Int) : Int :=
  match n with
  | 0 => empty
  | k+1 => peak f k

theorem atMost {n i : Nat} {f : Nat → Int} {empty limit : Int}
    (hi : i < n) (h : maximum n f empty ≤ limit) : f i ≤ limit := by
  cases n with
  | zero => omega
  | succ k =>
    change peak f k ≤ limit at h
    induction k with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact h
    | succ k ih =>
      rw [peak, Int.max_le] at h
      by_cases e : i = k+1
      · rw [e]; exact h.2
      · exact ih (by omega) h.1

variable {A K : Type}

def Round.emits (t : A) (x : Int) (n : Nat) : Round A → Prop
  | .done a y => t = a ∧ x = y ∧ n = 0
  | .stuck => False
  | .tick r => ∃ m, n = m + 1 ∧ r.emits t x m
  | .test g l r => if g then l.emits t x n else r.emits t x n
  | .both l r => l.emits t x n ∨ r.emits t x n

theorem Round.post {t x n b} {r : Round A} {q : A → Int → Prop}
    (valid : r.safe q b) (e : r.emits t x n) : q t x := by
  induction r generalizing b n with
  | done a y => obtain ⟨rfl,rfl,rfl⟩ := e; exact valid
  | stuck => exact False.elim e
  | tick r ih => obtain ⟨m,_,hm⟩ := e; exact ih valid.2 hm
  | test g l r il ir =>
    cases g
    · exact ir (valid.2 (by decide)) e
    · exact il (valid.1 rfl) e
  | both l r il ir => exact Or.elim e (il valid.1) (ir valid.2)

theorem Round.lower_iff {S R : Type} {body : S → Code S R} {k : A → Int → Code S R}
    (r : Round A) {y n} : Runs body (r.lower k) y n ↔
      ∃ t x a b, r.emits t x a ∧ Runs body (k t x) y b ∧ n = a+b := by
  induction r generalizing n with
  | done t x =>
    constructor
    · exact fun h => ⟨t,x,0,n,⟨rfl,rfl,rfl⟩,h,(Nat.zero_add n).symm⟩
    · rintro ⟨_,_,_,b,⟨rfl,rfl,rfl⟩,h,rfl⟩
      rw [Nat.zero_add]
      exact h
  | stuck => simp [lower,emits]; intro h; cases h
  | tick r ih =>
    constructor
    · intro run
      cases run with
      | tick sub =>
        obtain ⟨t,x,a,b,e,h,rfl⟩ := ih.mp sub
        exact ⟨t,x,a+1,b,⟨a,rfl,e⟩,h,by omega⟩
    · rintro ⟨t,x,a,b,⟨m,rfl,e⟩,h,rfl⟩
      rw [show m+1+b = m+b+1 by omega]
      exact .tick (ih.mpr ⟨t,x,m,b,e,h,rfl⟩)
  | test g l r il ir =>
    cases g
    · simp only [lower,emits,Bool.false_eq_true,↓reduceIte,← ir]
      exact ⟨fun h => by cases h <;> simp_all, Runs.no (by decide)⟩
    · simp only [lower,emits,↓reduceIte,← il]
      exact ⟨fun h => by cases h <;> simp_all, Runs.yes rfl⟩
  | both l r il ir =>
    constructor
    · intro run
      cases run with
      | left h =>
        obtain ⟨t,x,a,b,e,k',eq⟩ := il.mp h
        exact ⟨t,x,a,b,Or.inl e,k',eq⟩
      | right h =>
        obtain ⟨t,x,a,b,e,k',eq⟩ := ir.mp h
        exact ⟨t,x,a,b,Or.inr e,k',eq⟩
    · rintro ⟨t,x,a,b,e,h,eq⟩
      exact Or.elim e (fun f => .left (il.mpr ⟨t,x,a,b,f,h,eq⟩))
        (fun f => .right (ir.mpr ⟨t,x,a,b,f,h,eq⟩))

namespace Model

theorem ticks_iff {S R : Type} {body : S → Code S R} {c : Code S R} {y n} (a : Nat) :
    Runs body (ticks a c) y n ↔ ∃ b, Runs body c y b ∧ n = a+b := by
  induction a generalizing n with
  | zero => simp [ticks]
  | succ a ih =>
    constructor
    · intro h
      cases h with
      | tick h =>
        obtain ⟨b,r,rfl⟩ := ih.mp h
        exact ⟨b,r,by omega⟩
    · rintro ⟨b,r,rfl⟩
      rw [Nat.succ_add]
      exact .tick (ih.mpr ⟨b,r,rfl⟩)

variable (m : Model A K)

theorem step_iff {i s xs z n} (hi : i < m.n) :
    Runs m.body (m.body (i,s,xs)) z n ↔
    ∃ t x a b, (m.step i s).emits t x a ∧
      Runs m.body (m.body (i+1,t,xs.set i x)) z b ∧ n = (a+b)+1 := by
  have eq : m.body (i,s,xs) = Code.tick ((m.step i s).lower
      (fun t x => .invoke (i+1,t,xs.set i x) .done)) := by simp [body,hi]
  rw [eq]
  constructor
  · intro run
    cases run with
    | tick sub =>
      obtain ⟨t,x,a,b,e,h,rfl⟩ := (Round.lower_iff _).mp sub
      cases h with
      | invoke call tail =>
        cases tail
        exact ⟨t,x,a,_,e,call,rfl⟩
  · rintro ⟨t,x,a,b,e,h,rfl⟩
    exact .tick ((Round.lower_iff _).mpr ⟨t,x,a,b,e,.invoke h (.done _),rfl⟩)

theorem exit_iff {s xs z n} :
    Runs m.body (m.body (m.n,s,xs)) z n ↔ m.exit s ∧ z = xs ∧ n = m.finish+1 := by
  have eq : m.body (m.n,s,xs) = .tick (.test (m.exit s) (ticks m.finish (.done xs)) .stuck) := by
    simp [body]
  rw [eq]
  constructor
  · intro h
    cases h with
    | tick sub =>
      cases sub with
      | yes hg ht =>
        obtain ⟨_,h,rfl⟩ := (ticks_iff _).mp ht
        cases h
        exact ⟨hg,rfl,rfl⟩
      | no _ bad => cases bad
  · rintro ⟨e,rfl,rfl⟩
    exact .tick (.yes e ((ticks_iff _).mpr ⟨0,.done _,rfl⟩))

/-- Joint invariant of the algorithm and a feasible challenger. The challenger
    is never read by the algorithm and may make different choices throughout. -/
abbrev Relation (A K : Type) := Nat → A → (K → Int) → Int → Int → Prop

def fits (v : K → Int) : Prop := ∀ r, v r ≤ m.limit r

def add (i : Nat) (v : K → Int) (y : Int) : K → Int :=
  fun r => v r + m.contribution r i y

structure Comparison (rel : Relation A K) (goal : Int → Int → Prop) : Prop where
  start : rel 0 m.seed (fun _ => 0) 0 0
  positive : ∀ i, i < m.n → ∀ y, m.domain y → ∀ r, 0 ≤ m.contribution r i y
  preserve : ∀ i s, i < m.n → m.inv i s → ∀ v a b, m.fits v → rel i s v a b →
    (m.step i s).safe (fun t x => ∀ y, m.domain y → m.fits (m.add i v y) →
      rel (i+1) t (m.add i v y) (a + m.score i x) (b + m.score i y)) m.perItem
  finish : ∀ s, m.inv m.n s → ∀ v a b, m.fits v → rel m.n s v a b → goal a b

def spent (ys : List Int) (i : Nat) : K → Int := fun r => sum (m.contribution r) ys i

variable {rel : Relation A K} {goal : Int → Int → Prop}

theorem fits_prefix (proof : m.Comparison rel goal) {ys} (good : m.feasible ys)
    {i : Nat} (hi : i ≤ m.n) : m.fits (m.spent ys i) := by
  intro r
  refine Int.le_trans ?_ (good.2.2 r)
  suffices ∀ j, i ≤ j → j ≤ m.n → sum (m.contribution r) ys i ≤ sum (m.contribution r) ys j from
    this m.n hi (by omega)
  intro j h
  induction h with
  | refl => intro; exact Int.le_refl _
  | @step j _ ih =>
    intro h
    rw [sum]
    have := proof.positive j h _ (good.2.1 j h) r
    have := ih (by omega)
    omega

theorem comparison (laws : m.Laws) (proof : m.Comparison rel goal)
    {z ys n} (run : Runs m.body m.start z n) (good : m.feasible ys) :
    goal (sum m.score z m.n) (sum m.score ys m.n) := by
  suffices ∀ k i s xs b, i + k = m.n → m.n = xs.length → m.inv i s →
      rel i s (m.spent ys i) (sum m.score xs i) (sum m.score ys i) →
      Runs m.body (m.body (i,s,xs)) z b → goal (sum m.score z m.n) (sum m.score ys m.n)
      from by
        obtain ⟨b,h,_⟩ := (ticks_iff _).mp run
        exact this m.n 0 m.seed (List.replicate m.n m.initial) b (by omega) (by simp)
          laws.start proof.start h
  intro k
  induction k with
  | zero =>
    intro i s xs b he _ inv prev exec
    have pos : i = m.n := by omega
    subst i
    obtain ⟨_,rfl,_⟩ := m.exit_iff.mp exec
    exact proof.finish s inv _ _ _ (m.fits_prefix proof good (Nat.le_refl _)) prev
  | succ k ih =>
    intro i s xs b he size inv prev exec
    have hi : i < m.n := by omega
    obtain ⟨t,x,_,b',e,tail,_⟩ := (m.step_iff hi).mp exec
    have localOk := Round.post (laws.preserve i s hi inv) e
    have next := Round.post (proof.preserve i s hi inv _ _ _ (m.fits_prefix proof good (by omega)) prev) e
    have lt : i < xs.length := by omega
    apply ih (i+1) t (xs.set i x) b' (by omega) (by simp [size]) localOk.1 _ tail
    rw [advance _ _ _ lt, sum]
    exact next _ (good.2.1 i hi) (m.fits_prefix proof good hi)

end Model

/-- Direct evaluation constructs suffixes by cons. It needs no step budget,
    mutable output buffer, or pre-enumerated traces. A stuck arm fails the tree. -/
abbrev Answers := Outputs (List Int)

def Round.eval (k : A → Option Answers) : Round A → Option Answers
  | .done a x => (k a).map (List.map fun y => (x :: y.1, y.2 + 1))
  | .stuck => none
  | .tick r => (r.eval k).map (List.map fun y => (y.1,y.2+1))
  | .test g l r => if g then l.eval k else r.eval k
  | .both l r => do return (← l.eval k) ++ (← r.eval k)

theorem Round.evaluated {k : A → Option Answers} {q : A → Int → Prop} {b : Nat} {r : Round A}
    (ok : r.safe q b) (next : ∀ t x, q t x → ∃ rs, k t = some rs) :
    ∃ rs, r.eval k = some rs ∧ ∀ z n, (z,n) ∈ rs ↔
      ∃ t x a ys m tail, r.emits t x a ∧ k t = some tail ∧ (ys,m) ∈ tail ∧
        z = x :: ys ∧ n = a+m+1 := by
  induction r generalizing b with
  | stuck => exact False.elim ok
  | done t x =>
    obtain ⟨tail,e⟩ := next t x ok
    rw [eval,e]
    refine ⟨_,rfl,?_⟩
    intro z n
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨ys,m⟩,h,eqp⟩
      cases eqp
      exact ⟨t,x,0,ys,m,tail,⟨rfl,rfl,rfl⟩,e,h,rfl,by omega⟩
    · rintro ⟨_,_,_,ys,m,vs,⟨rfl,rfl,rfl⟩,eq,h,rfl,rfl⟩
      rw [e] at eq
      cases eq
      exact ⟨(ys,m),h,by simp⟩
  | tick r ih =>
    obtain ⟨vs,eq,mem⟩ := ih ok.2
    rw [eval,eq]
    refine ⟨_,rfl,?_⟩
    intro z n
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨w,d⟩,h,eqp⟩
      cases eqp
      obtain ⟨t,x,a,ys,m,tail,em,e,hz,rfl,rfl⟩ := (mem w d).mp h
      exact ⟨t,x,a+1,ys,m,tail,⟨a,rfl,em⟩,e,hz,rfl,by omega⟩
    · rintro ⟨t,x,_,ys,m,tail,⟨a,rfl,em⟩,e,hz,rfl,rfl⟩
      exact ⟨(x::ys,a+m+1),(mem _ _).mpr ⟨t,x,a,ys,m,tail,em,e,hz,rfl,rfl⟩,
        Prod.ext rfl (by dsimp; omega)⟩
  | test g l r il ir =>
    cases g
    · simpa only [eval,emits,Bool.false_eq_true,↓reduceIte] using ir (ok.2 (by decide))
    · simpa only [eval,emits,↓reduceIte] using il (ok.1 rfl)
  | both l r il ir =>
    obtain ⟨ls,el,ml⟩ := il ok.1
    obtain ⟨rs,er,mr⟩ := ir ok.2
    refine ⟨ls++rs,by simp [eval,el,er],?_⟩
    intro z n
    rw [List.mem_append,ml,mr]
    constructor
    · rintro (⟨t,x,a,ys,m,tail,e,h⟩ | ⟨t,x,a,ys,m,tail,e,h⟩)
      · exact ⟨t,x,a,ys,m,tail,Or.inl e,h⟩
      · exact ⟨t,x,a,ys,m,tail,Or.inr e,h⟩
    · rintro ⟨t,x,a,ys,m,tail,e,h⟩
      exact Or.elim e (fun f => Or.inl ⟨t,x,a,ys,m,tail,f,h⟩)
        (fun f => Or.inr ⟨t,x,a,ys,m,tail,f,h⟩)

namespace Model
variable (m : Model A K)

def collect : Nat → Nat → A → Option Answers
  | 0,_,s => if m.exit s then some [([],m.finish+1)] else none
  | k+1,i,s => (m.step i s).eval (collect k (i+1))

def execute : Option Answers :=
  (m.collect m.n 0 m.seed).map (List.map fun r => (r.1,m.setup+r.2))

theorem suffix (laws : m.Laws) (k i : Nat) (s : A) (size : i+k=m.n) (inv : m.inv i s) :
    ∃ rs, m.collect k i s = some rs ∧ ∀ pre : List Int, pre.length = i → ∀ z n,
    Runs m.body (m.body (i,s,pre ++ List.replicate k m.initial)) z n ↔
      ∃ ys, (ys,n) ∈ rs ∧ z = pre ++ ys := by
  induction k generalizing i s with
  | zero =>
    have : i = m.n := by omega
    subst i
    have exit := (laws.close s inv).1
    refine ⟨[([],m.finish+1)],by simp [collect,exit],?_⟩
    intro pre _ z n
    rw [m.exit_iff]
    constructor
    · rintro ⟨_,rfl,rfl⟩
      exact ⟨[],List.mem_singleton_self _,rfl⟩
    · rintro ⟨ys,hit,rfl⟩
      cases List.mem_singleton.mp hit
      exact ⟨exit,rfl,rfl⟩
  | succ k ih =>
    have hi : i < m.n := by omega
    have valid := laws.preserve i s hi inv
    have next := fun t => ih (i+1) t (by omega)
    obtain ⟨rs,e,mem⟩ := Round.evaluated (k := m.collect k (i+1)) valid
      (fun t _ post => (next t post.1).imp fun _ h => h.1)
    refine ⟨rs,e,?_⟩
    intro pre len z n
    have buf (x : Int) : (pre ++ List.replicate (k+1) m.initial).set i x =
        (pre ++ [x]) ++ List.replicate k m.initial := by
      simp [List.set_append_right _ _ (Nat.le_of_eq len),List.replicate_succ,len]
    rw [m.step_iff hi]
    constructor
    · rintro ⟨t,x,a,b,em,run,rfl⟩
      obtain ⟨tail,h,rel⟩ := next t (Round.post valid em).1
      rw [buf] at run
      obtain ⟨ys,hit,rfl⟩ := (rel (pre++[x]) (by simp [len]) z b).mp run
      exact ⟨x::ys,(mem _ _).mpr ⟨t,x,a,ys,b,tail,em,h,hit,rfl,rfl⟩,by simp⟩
    · rintro ⟨out,h,rfl⟩
      obtain ⟨t,x,a,ys,b,tail,em,eq,hit,rfl,rfl⟩ := (mem _ _).mp h
      obtain ⟨tail',h',rel⟩ := next t (Round.post valid em).1
      rw [eq] at h'
      cases h'
      refine ⟨t,x,a,b,em,?_,rfl⟩
      rw [buf]
      exact (rel (pre++[x]) (by simp [len]) _ b).mpr ⟨ys,hit,by simp⟩

theorem execute_iff (laws : m.Laws) :
    ∃ rs, m.execute = some rs ∧ ∀ z n, (z,n) ∈ rs ↔ Runs m.body m.start z n := by
  obtain ⟨tail,h,rel⟩ := m.suffix laws m.n 0 m.seed (by omega) laws.start
  rw [execute,h]
  refine ⟨_,rfl,?_⟩
  intro z n
  rw [List.mem_map,start,ticks_iff]
  constructor
  · rintro ⟨⟨ys,b⟩,hit,eqp⟩
    cases eqp
    exact ⟨b,(rel [] rfl ys b).mpr ⟨ys,hit,rfl⟩,rfl⟩
  · rintro ⟨b,run,rfl⟩
    obtain ⟨ys,hit,eq⟩ := (rel [] rfl z b).mp run
    subst z
    exact ⟨(ys,b),hit,rfl⟩

end Model

end ORProof.VectorFold
