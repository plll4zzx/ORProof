import ORProof.Audit

/- A mask represents a set of zero-based columns. Each plane of a binary
   coefficient vector holds one bit for all columns. No machine-word limit. -/
namespace ORProof.Packed

abbrev Point := Nat → Int
abbrev Planes := List Nat
def parity (p q c : Nat) := p ^^^ q ^^^ c
def majority (p q c : Nat) := (p &&& q) ||| ((p ^^^ q) &&& c)
def mass (x : Point) (m : Nat) : Nat → Int
  | 0 => 0
  | n+1 => mass x m n + (if m.testBit n then x n else 0)

theorem zero (x : Point) (n : Nat) : mass x 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mass,ih]

theorem nonneg {x : Point} (h : ∀ i, 0 ≤ x i) (m n : Nat) : 0 ≤ mass x m n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [mass]
    split <;> have := h n <;> omega

theorem add3 (x : Point) (p q c n : Nat) :
    mass x (parity p q c) n + 2 * mass x (majority p q c) n =
    mass x p n + mass x q n + mass x c n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass,parity,majority,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
    unfold parity majority at ih
    cases p.testBit n <;> cases q.testBit n <;> cases c.testBit n <;> simp <;> omega

def value (x : Point) (n : Nat) : Planes → Int
  | [] => 0
  | m::ms => mass x m n + 2 * value x n ms

def bump : Planes → Nat → Planes
  | [], c => if c == 0 then [] else [c]
  | p::ps,c => if c == 0 then p::ps else parity p 0 c :: bump ps (majority p 0 c)

def plus : Planes → Planes → Nat → Planes
  | [], b, c => bump b c
  | p::ps, b, c => match b with
    | [] => bump (p::ps) c
    | q::qs => parity p q c :: plus ps qs (majority p q c)

theorem bump_ok (x : Point) (n : Nat) (a : Planes) (c : Nat) :
    value x n (bump a c) = value x n a + mass x c n := by
  induction a generalizing c with
  | nil =>
    rw [bump]
    split <;> simp_all [value,zero]
  | cons p ps ih =>
    rw [bump]
    split
    · simp_all [zero]
    · rw [value,ih,value]
      have := add3 x p 0 c n
      rw [zero] at this
      omega

theorem plus_ok (x : Point) (n : Nat) (a b : Planes) (c : Nat) :
    value x n (plus a b c) = value x n a + value x n b + mass x c n := by
  induction a generalizing b c with
  | nil => simp [plus,value,bump_ok]
  | cons p ps ih =>
    cases b with
    | nil => simp [plus,bump_ok,value]
    | cons q qs =>
      simp only [plus,value,ih]
      have := add3 x p q c n
      omega

def times (m : Nat) : Nat → Nat → Planes
  | 0, _ => []
  | d+1, w => if w == 0 then [] else
    (if w%2 = 1 then m else 0)::times m d (w/2)

theorem times_ok (x : Point) (n m d w : Nat) (hw : w < 2^d) :
    value x n (times m d w) = (w : Int) * mass x m n := by
  induction d generalizing w with
  | zero =>
    simp at hw
    simp [hw,times,value]
  | succ d ih =>
    rw [Nat.pow_succ] at hw
    rw [times]
    split
    · simp_all [value]
    · rw [value,ih _ (by omega),← Int.mul_assoc]
      split
      · have eq : (w : Int) = 1+2*((w/2:Nat):Int) := by omega
        rw [eq,Int.add_mul,Int.one_mul]
      · rw [zero,Int.zero_add]
        congr 1
        omega


-- A regular term is a signed unit row plus a constant. A triangle has
-- three source rows and a proposed majority. A fee is part of the objective.
inductive Term where
  | row (w : Nat) (rhs : Int) (pos neg : Nat)
  | cut (w a b c out : Nat)
  | fee (w pos neg : Nat)

def Term.assume (x : Point) (n : Nat) : Term → Prop
  | .row _ r p q => r + mass x p n ≤ mass x q n
  | .cut _ a b c _ => mass x a n ≤ 1 ∧ mass x b n ≤ 1 ∧ mass x c n ≤ 1
  | .fee .. => True

def Term.price (x : Point) (n : Nat) : Term → Int
  | .fee w p q => (w : Int) * (mass x p n - mass x q n)
  | _ => 0

structure Sum where
  p : Planes
  q : Planes
  r : Int
  deriving DecidableEq

def join (u v : Sum) : Sum := ⟨plus u.p v.p 0, plus u.q v.q 0, u.r + v.r⟩
def score (x : Point) (n : Nat) (s : Sum) := s.r + value x n s.p - value x n s.q

theorem score_join (x : Point) (n : Nat) (u v : Sum) :
    score x n (join u v) = score x n u + score x n v := by
  simp only [score,join,plus_ok,zero]
  omega

def product (w p q : Nat) (r : Int) : Sum :=
  ⟨times p 64 w, times q 64 w, (w : Int)*r⟩

theorem score_product (x : Point) (n w p q : Nat) (r : Int) (h : w < 2^64) :
    score x n (product w p q r) = (w : Int)*(r + mass x p n - mass x q n) := by
  simp only [score,product,times_ok x n _ _ w h,Int.mul_sub,Int.mul_add]

def Term.ok (k : Nat) : Term → Bool
  | .row w .. => decide (w < 2^64)
  | .cut w a b c d => decide (w < 2^64) && (majority a b c == d)
  | .fee w .. => decide (k*w < 2^64)

def Term.vector (k : Nat) : Term → Sum
  | .row w r p q => product w p q r
  | .cut w _ _ _ d => product w d 0 (-1)
  | .fee w p q => product (k*w) p q 0

theorem justified (x : Point) (n k : Nat) (h : ∀ i, 0 ≤ x i)
    (t : Term) (good : t.ok k = true) (sat : t.assume x n) :
    score x n (t.vector k) ≤ (k : Int)*t.price x n := by
  cases t with
  | row w r p q =>
    simp [Term.ok] at good
    simp only [Term.assume] at sat
    simp only [Term.vector,Term.price,score_product x n _ _ _ _ good,Int.mul_zero]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  | cut w a b c d =>
    simp [Term.ok] at good
    obtain ⟨hw,rfl⟩ := good
    simp only [Term.assume] at sat
    have := add3 x a b c n
    have hp := nonneg h (parity a b c) n
    simp only [Term.vector,Term.price,score_product x n _ _ _ _ hw,Int.mul_zero,zero]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  | fee w p q =>
    simp [Term.ok] at good
    simp only [Term.vector,Term.price,score_product x n _ _ _ _ good,Int.zero_add,
      Int.natCast_mul,Int.mul_assoc]
    exact Int.le_refl _

def total (k : Nat) : List Term → Sum
  | [] => ⟨[],[],0⟩
  | t::ts => join (t.vector k) (total k ts)

def cost (x : Point) (n : Nat) (ts : List Term) := (ts.map (Term.price x n)).sum
def Sat (x : Point) (n : Nat) (ts : List Term) := ∀ t ∈ ts, t.assume x n
def Bound (k : Nat) (ts : List Term) (s : Sum) : Prop :=
  ∀ x n, (∀ i, 0 ≤ x i) → Sat x n ts → score x n s ≤ (k : Int)*cost x n ts

theorem batch (k : Nat) (ts : List Term) (s : Sum) (ok : ts.all (Term.ok k) = true)
    (eq : total k ts = s) : Bound k ts s := by
  subst s
  intro x n h hs
  induction ts with
  | nil => simp [total,score,value,cost]
  | cons t ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have a := justified x n k h t ok.1 (hs t (by simp))
    have b := ih ok.2 (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    have e : cost x n (t::ts) = t.price x n + cost x n ts := by simp [cost]
    rw [total,score_join,e,Int.mul_add]
    exact Int.add_le_add a b

private theorem sumJoin (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih,Int.add_assoc]

theorem merge {k : Nat} {ts us : List Term} {s t : Sum} (v : Sum)
    (a : Bound k ts s) (b : Bound k us t) (eq : join s t = v) :
    Bound k (ts ++ us) v := by
  subst v
  intro x n h hs
  have l := a x n h (fun u hu => hs u (List.mem_append_left _ hu))
  have r := b x n h (fun u hu => hs u (List.mem_append_right _ hu))
  have e : cost x n (ts ++ us) = cost x n ts + cost x n us := by simp [cost,sumJoin]
  rw [score_join,e,Int.mul_add]
  exact Int.add_le_add l r


theorem value_nonneg {x : Point} (hx : ∀ i, 0 ≤ x i) (n : Nat) (ps : Planes) :
    0 ≤ value x n ps := by
  induction ps with
  | nil => exact Int.le_refl _
  | cons p ps ih =>
    have := nonneg hx p n
    rw [value]
    omega

def same : Planes → Planes → Bool
  | [],ys => ys.all (· == 0)
  | p::ps,ys => match ys with
    | [] => p == 0 && ps.all (· == 0)
    | q::qs => p == q && same ps qs

theorem same_ok (x : Point) (n : Nat) (ps qs : Planes) (eq : same ps qs = true) :
    value x n ps = value x n qs := by
  have z (ts : Planes) (h : ts.all (· == 0) = true) : value x n ts = 0 := by
    induction ts with
    | nil => rfl
    | cons _ _ ih =>
      simp at h
      simp [h.1,value,zero,ih (by simpa using h.2)]
  induction ps generalizing qs with
  | nil => exact (z qs eq).symm
  | cons p ps ih =>
    cases qs with
    | nil => exact z _ eq
    | cons q qs =>
      simp [same] at eq
      rw [value,value,eq.1,ih qs eq.2]

theorem finish {k : Nat} {ts : List Term} {s : Sum} (h : Bound k ts s)
    (slack : Planes) (z : Int) (pos : 0 < k)
    (matchAll : same s.p (plus s.q slack 0) = true)
    (gap : (k : Int)*(z-1) < s.r) :
    ∀ x n, (∀ i, 0 ≤ x i) → Sat x n ts → z ≤ cost x n ts := by
  intro x n hx ht
  have b := h x n hx ht
  unfold score at b
  rw [same_ok x n _ _ matchAll,plus_ok,zero] at b
  have := value_nonneg hx n slack
  apply Classical.byContradiction
  intro bad
  have := Int.mul_le_mul_of_nonneg_left (show cost x n ts ≤ z-1 by omega)
    (show (0 : Int) ≤ (k : Int) by omega)
  omega

end ORProof.Packed
