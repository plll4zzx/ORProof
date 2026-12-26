/- Full signed-unit models. The tree is an index into an ordered collection
   of inequalities. Only membership can justify a selected multiplier. -/
namespace ORProof.Frame
open ORProof.Packed ORProof.SparseBytes
open ORProof.SparseDual (Row dot)

structure Line where
  r : Int
  p : Nat
  q : Nat
  deriving DecidableEq

def Line.holds (x : Point) (n : Nat) (l : Line) : Prop :=
  l.r + mass x l.p n ≤ mass x l.q n

def boxLine (first upper k : Nat) : Line :=
  let bit := 2^(first+k/2)
  if k%2 == 0 then ⟨0,0,bit⟩ else ⟨-(upper : Int),bit,0⟩

inductive Tree where
  | leaf (lines : List Line)
  | box (first count upper : Nat)
  | fork (pivot : Nat) (a b : Tree)

def contents : Tree → List Line
  | .leaf ls => ls
  | .box f c u => (List.range (2*c)).map (boxLine f u)
  | .fork _ a b => contents a ++ contents b

def pickLine : Tree → Nat → Option Line
  | .leaf ls,i => ls[i]?
  | .box f c u,i => if i < 2*c then some (boxLine f u i) else none
  | .fork pivot a b,i => if i < pivot then pickLine a i else pickLine b (i-pivot)

-- Membership suffices for the bound. Also certify that each address really
-- is its zero-based position, including the two inequalities per bound.
def span? : Tree → Option Nat
  | .leaf ls => some ls.length
  | .box _ c _ => some (2*c)
  | .fork k a b => if span? a == some k then (span? b).map (k+·) else none

theorem spanJoin {a b : Tree} {i j : Nat}
    (l : span? a = some i) (r : span? b = some j) :
    span? (.fork i a b) = some (i+j) := by
  simp [span?,l,r]

def Indexed (t : Tree) (w : Nat) :=
  (contents t).length = w ∧ ∀ i, pickLine t i = (contents t)[i]?

theorem indexed (t : Tree) (w : Nat) (h : span? t = some w) : Indexed t w := by
  induction t generalizing w with
  | leaf ls =>
    simp only [span?,Option.some.injEq] at h
    exact ⟨h,fun _ => rfl⟩
  | box f c u =>
    simp only [span?,Option.some.injEq] at h
    refine ⟨by simp [contents,h],?_⟩
    intro i
    rw [pickLine,contents,List.getElem?_map]
    split
    · rw [List.getElem?_range (by assumption)]
      rfl
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
      rfl
  | fork k a b ha hb =>
    rw [span?] at h
    split at h
    · rename_i left
      obtain ⟨lenA,ea⟩ := ha _ (eq_of_beq left)
      cases right : span? b with
      | none => simp [right] at h
      | some j =>
        obtain ⟨lenB,eb⟩ := hb _ right
        simp [right] at h
        refine ⟨by rw [contents,List.length_append,lenA,lenB,h],?_⟩
        intro i
        rw [pickLine,contents]
        split
        · rw [List.getElem?_append_left (by omega),ea]
        · rw [List.getElem?_append_right (by omega),lenA,eb]
    · contradiction

theorem member {l : Line} {t : Tree} {i : Nat} (h : pickLine t i = some l) :
    l ∈ contents t := by
  induction t generalizing i with
  | leaf ls => exact List.mem_of_getElem? h
  | box f c u =>
    rw [pickLine] at h
    split at h
    · exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by assumption),Option.some.inj h⟩
    · contradiction
  | fork k a b ha hb =>
    rw [contents,List.mem_append]
    rw [pickLine] at h
    split at h
    · exact .inl (ha h)
    · exact .inr (hb h)

def Meets (x : Point) (n : Nat) (t : Tree) := ∀ l ∈ contents t, l.holds x n

def lookupOK (t : Tree) (i : Nat) (l : Line) := decide (pickLine t i = some l)

def supports (t : Tree) : Term → List Nat → Bool
  | .row _ r p q,[i] => lookupOK t i ⟨r,p,q⟩
  | .cut _ a b c _,[i,j,k] =>
    lookupOK t i ⟨-1,a,0⟩ && lookupOK t j ⟨-1,b,0⟩ && lookupOK t k ⟨-1,c,0⟩
  | .fee ..,[] => true
  | _,_ => false

def traceRows (t : Tree) : List Term → List (List Nat) → Bool
  | [],[] => true
  | s::ss,is::iss => supports t s is && traceRows t ss iss
  | _,_ => false

theorem used {x : Point} {n : Nat} {t : Tree} (hx : Meets x n t)
    {s : Term} {ids : List Nat} (h : supports t s ids) : s.assume x n := by
  have e {i : Nat} {l : Line} (a : lookupOK t i l) := hx _ (member (of_decide_eq_true a))
  unfold supports at h
  split at h
  · exact e h
  · simp only [Bool.and_eq_true] at h
    have a := e h.1.1
    have b := e h.1.2
    have c := e h.2
    simp only [Line.holds,Term.assume,zero] at *
    omega
  · trivial
  · contradiction

def Sound (t : Tree) (ts : List Term) := ∀ x n, Meets x n t → Sat x n ts

theorem traceOK (t : Tree) (ts : List Term) (ids : List (List Nat))
    (h : traceRows t ts ids) : Sound t ts := by
  induction ts generalizing ids with
  | nil => simp [Sound,Sat]
  | cons s ss ih =>
    cases ids with
    | nil => contradiction
    | cons _ is =>
      simp only [traceRows,Bool.and_eq_true] at h
      intro x n hx u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact used hx h.1
      · exact ih _ h.2 x n hx u hu

theorem traceJoin {t : Tree} {a b : List Term} (l : Sound t a) (r : Sound t b) :
    Sound t (a ++ b) := by
  intro x n hx u hu
  rcases List.mem_append.mp hu with h|h
  · exact l x n hx u h
  · exact r x n hx u h

def binary (s n i : Nat) : Int := if i < n && s.testBit i then 1 else 0

theorem bitBounds (s n i : Nat) : 0 ≤ binary s n i ∧ binary s n i ≤ 1 := by
  unfold binary
  split <;> omega

theorem meetBox (s n f c u : Nat) (ok : 0 < u) :
    Meets (binary s n) n (.box f c u) := by
  have single (i j : Nat) : mass (binary s n) (2^i) j =
      if i < j then binary s n i else 0 := by
    induction j with
    | zero => simp [mass]
    | succ j ih =>
      simp only [mass,ih,Nat.testBit_two_pow,decide_eq_true_eq]
      by_cases h : i = j
      · subst i; simp
      · simp [h,show i < j+1 ↔ i < j by omega]
  intro l hl
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
  have := bitBounds s n (f+k/2)
  simp only [boxLine,Line.holds]
  split <;> simp only [zero,single] <;> split <;> omega

theorem meetJoin {s n : Nat} {a b : Tree} (k : Nat)
    (l : Meets (binary s n) n a) (r : Meets (binary s n) n b) :
    Meets (binary s n) n (.fork k a b) := by
  intro v h
  rcases List.mem_append.mp h with h|h
  · exact l _ h
  · exact r _ h

def ones (_ : Nat) : Int := 1

theorem masked (s n m j : Nat) (le : j ≤ n) :
    mass (binary s n) m j = mass ones (m &&& s) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [mass,ih (by omega),Nat.testBit_and,binary,ones]
    cases m.testBit j <;> cases s.testBit j <;> simp [show j < n by omega]

def countOK (n : Nat) : Nat → List Nat → Bool
  | m,[] => m == 0
  | m,i::is => decide (i < n) && m.testBit i && countOK n (m ^^^ 2^i) is

theorem counted {n m : Nat} {is : List Nat} (ok : countOK n m is) :
    mass ones m n = (is.length : Int) := by
  induction is generalizing m with
  | nil => simp [countOK] at ok; simp [ok,zero]
  | cons i is ih =>
    simp only [countOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [clear ones m i n ok.1.1 ok.1.2,ih ok.2]
    simp [ones]

abbrev Hit := List Nat × List Nat
def tally (s n p q : Nat) (w : Hit) :=
  countOK n (p &&& s) w.1 && countOK n (q &&& s) w.2

def diff (w : Hit) := (w.1.length : Int) - w.2.length

theorem tallied {s n p q : Nat} {w : Hit} (ok : tally s n p q w) :
    mass (binary s n) p n - mass (binary s n) q n = diff w := by
  simp only [tally,Bool.and_eq_true] at ok
  rw [masked _ _ _ _ (Nat.le_refl n),masked _ _ _ _ (Nat.le_refl n),counted ok.1,counted ok.2]
  rfl

def checkLines (s n : Nat) : List Line → List Hit → Bool
  | [],[] => true
  | l::ls,w::ws => tally s n l.p l.q w && decide (l.r + diff w ≤ 0) && checkLines s n ls ws
  | _,_ => false

theorem meetLeaf (s n : Nat) (ls : List Line) (ws : List Hit)
    (ok : checkLines s n ls ws) : Meets (binary s n) n (.leaf ls) := by
  induction ls generalizing ws with
  | nil => simp [Meets,contents]
  | cons l ls ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [checkLines,Bool.and_eq_true,decide_eq_true_eq] at ok
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have := tallied ok.1.1
        unfold Line.holds
        omega
      · exact ih _ ok.2 v hv

def pay (s n : Nat) : List Term → List Hit → Int → Bool
  | [],[],u => u == 0
  | .fee k p q::ts,w::ws,u =>
    tally s n p q w && pay s n ts ws (u - (k : Int)*diff w)
  | _,_,_ => false

theorem paid (s n : Nat) (ts : List Term) (ws : List Hit) (u : Int)
    (ok : pay s n ts ws u) : cost (binary s n) n ts = u := by
  induction ts generalizing ws u with
  | nil =>
    cases ws <;> simp [pay,cost] at *
    exact ok.symm
  | cons t ts ih =>
    cases ws with
    | nil => cases t <;> contradiction
    | cons w ws =>
      cases t with
      | fee k p q =>
        simp only [pay,Bool.and_eq_true] at ok
        have eq := ih _ _ ok.2
        simp only [cost,List.map_cons,List.sum_cons,Term.price,tallied ok.1] at *
        omega
      | _ => contradiction

def Feas (t : Tree) (n : Nat) (x : Point) := (∀ i, 0 ≤ x i) ∧ Meets x n t

def Interval (t : Tree) (n s : Nat) (c : List Term) (off z u : Int) : Prop :=
  Feas t n (binary s n) ∧ cost (binary s n) n c + off = u ∧
  ∀ x, Feas t n x → z ≤ cost x n c + off

theorem combine {t : Tree} {ts : List Term} {n s : Nat} {off z u : Int}
    (c : List Term) (ws : List Hit)
    (sat : Meets (binary s n) n t)
    (src : Sound t ts) (eq : fees ts = c)
    (price : pay s n c ws (u-off))
    (low : ∀ x, (∀ i, 0 ≤ x i) → Sat x n ts → z ≤ cost x n ts + off) :
    Interval t n s c off z u := by
  refine ⟨⟨fun i => (bitBounds _ _ _).1,sat⟩,?_,?_⟩
  · rw [paid _ _ _ _ _ price]
    omega
  · intro x h
    rw [← eq,charges]
    exact low x h.1 (src _ _ h.2)

def equalLines (n : Nat) : List Line → List Row → Bool
  | [],[] => true
  | l::ls,((0,b)::r)::rs => l.r == b && covers n r l.p l.q && equalLines n ls rs
  | _,_ => false

theorem sameLines (n : Nat) (ls : List Line) (rs : List Row)
    (h : equalLines n ls rs) (y : Point) (hy : y 0 = 1) :
    (∀ l ∈ ls, l.holds (liftPoint y n) n) ↔ (∀ r ∈ rs, dot y r ≤ 0) := by
  induction ls generalizing rs with
  | nil =>
    cases rs
    · simp
    · contradiction
  | cons l ls ih =>
    rcases rs with _|⟨a,rs⟩
    · contradiction
    rcases a with _|⟨⟨j,b⟩,r⟩
    · contradiction
    cases j
    case succ => contradiction
    simp only [equalLines] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp only [List.forall_mem_cons,Line.holds,dot,covered _ _ _ _ _ h.1.2,hy,Int.mul_one,h.1.1]
    have := ih _ h.2
    unfold Line.holds at this
    rw [this]
    exact and_congr (by omega) Iff.rfl

def answer (s n : Nat) : Point
  | 0 => 1
  | i+1 => binary s n i

theorem shifted (s n : Nat) : liftPoint (answer s n) n = binary s n := by
  funext i
  by_cases h : i < n <;> simp [liftPoint,answer,binary,h]

def aligned (m : Model) (t : Tree) (n base : Nat) (c : List Term) (off : Int) :=
  m.names.length == n && (List.range n).all (domain m.rows.toArray base) &&
    equalLines n (contents t) m.rows && m.objective.head? == some (0,off) &&
    priceMatch c n m.objective.tail

def Result (m : Model) (x : Point) (z u : Int) :=
  Feasible m x ∧ dot x m.objective = u ∧ ∀ y, Feasible m y → z ≤ dot y m.objective

theorem restore {m : Model} {t : Tree} {n base s : Nat} {c : List Term} {off z u : Int}
    (h : Interval t n s c off z u) (ok : aligned m t n base c off) :
    Result m (answer s n) z u := by
  simp only [aligned,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨_,hd⟩,hs⟩,head⟩,price⟩ := ok
  have costEq (y : Point) (hy : y 0 = 1) :
      dot y m.objective = cost (liftPoint y n) n c + off := by
    have e := price_ok y _ _ _ price n (Nat.le_refl _)
    cases hr : m.objective with
    | nil => simp [hr] at head
    | cons a r =>
      simp [hr] at head e
      rw [head,dot,hy,Int.mul_one,e]
      omega
  refine ⟨⟨rfl,(sameLines _ _ _ hs _ rfl).mp ?_⟩,?_,?_⟩
  · rw [shifted]
    exact h.1.2
  · rw [costEq _ rfl,shifted]
    exact h.2.1
  · intro y hy
    rw [costEq y hy.1]
    exact h.2.2 _ ⟨domain_ok m y hy hd,(sameLines _ _ _ hs y hy.1).mpr hy.2⟩

end ORProof.Frame

/- Compact syntax only. No predicate is discharged during elaboration. -/
open Lean in
elab "indices% " raw:str : term => do
  let mut m := 0
  for word in raw.getString.splitOn "," do
    let some i := word.toNat? | throwError "invalid bit position"
    m := m ||| (1 <<< i)
  pure (mkRawNatLit m)
