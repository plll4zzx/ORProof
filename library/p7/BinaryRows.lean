/- Unit-incidence binary MPS. A bit is an original row, a sublist selects
   column occurrences in order, including when two columns coincide. -/
namespace ORProof.BinaryRows
open Lean

structure Model where
  cover : Bool
  rows : Nat
  cols : List Nat
  deriving ToExpr

def pick : List Nat → List Bool → List Nat
  | a::xs, b::bs => if b then a::pick xs bs else pick xs bs
  | _, _ => []

theorem subsetPick (xs : List Nat) (bs : List Bool) : (pick xs bs).Sublist xs := by
  induction xs generalizing bs with
  | nil => simp [pick]
  | cons a xs ih =>
    cases bs with
    | nil => simp [pick]
    | cons b bs =>
      cases b
      · exact (ih bs).cons a
      · exact (ih bs).cons₂ a

def unionRows : List Nat → Nat
  | [] => 0
  | a::xs => a ||| unionRows xs

def separate : List Nat → Bool
  | [] => true
  | a::xs => (a &&& unionRows xs == 0) && separate xs

def satisfies (m : Model) (xs : List Nat) : Bool :=
  if m.cover then unionRows xs == 2^m.rows - 1 else separate xs

def cost (m : Model) (xs : List Nat) : Int :=
  if m.cover then xs.length else -(xs.length : Int)

def weight : List Nat → Nat → Nat
  | [], _ => 0
  | i::is, a => (a.testBit i).toNat + weight is a

theorem addWeight (is : List Nat) (a b : Nat) :
    weight is (a ||| b) + weight is (a &&& b) = weight is a + weight is b := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [weight, Nat.testBit_or, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> simp <;> omega

theorem zero (is : List Nat) : weight is 0 = 0 := by
  induction is <;> simp_all [weight]

theorem cap (is : List Nat) (v : Nat) : weight is v ≤ is.length := by
  induction is with
  | nil => simp [weight]
  | cons i is ih =>
    simp only [weight,List.length_cons]
    cases v.testBit i <;> simp <;> omega

theorem coverBound (m : Model) (is : List Nat) (yes : m.cover = true)
    (cert : m.cols.all (fun a => decide (weight is a ≤ 1)) = true)
    (xs : List Nat) (sub : xs.Sublist m.cols) (ok : satisfies m xs = true) :
    (weight is (2^m.rows-1) : Int) ≤ cost m xs := by
  simp [satisfies,yes] at ok
  have h : ∀ ys : List Nat, ys ⊆ m.cols → weight is (unionRows ys) ≤ ys.length := by
    intro ys
    induction ys with
    | nil => simp [unionRows,zero]
    | cons a ys ih =>
      intro inc
      have w : weight is a ≤ 1 := of_decide_eq_true (List.all_eq_true.mp cert a (inc (by simp)))
      have rest := ih (fun _ h => inc (List.mem_cons_of_mem _ h))
      have eq := addWeight is a (unionRows ys)
      simp only [unionRows,List.length_cons]
      omega
  have ans := h xs sub.subset
  rw [ok] at ans
  simp [cost,yes,ans]

/-- Removing a set bit decreases the row weight inside the declared universe. -/
theorem diff (is : List Nat) (a b : Nat)
    (sub : ∀ i, b.testBit i = true → a.testBit i = true) :
    weight is b < weight is a ∨
      (weight is b = weight is a ∧ ∀ i ∈ is, b.testBit i = a.testBit i) := by
  induction is with
  | nil => simp [weight]
  | cons i is ih =>
    simp only [weight]
    have h := sub i
    have bit : (b.testBit i).toNat ≤ (a.testBit i).toNat := by
      cases e : b.testBit i <;> cases f : a.testBit i <;> simp_all
    rcases ih with lt | ⟨eq,rest⟩
    · left; omega
    by_cases same : b.testBit i = a.testBit i
    · right
      exact ⟨by rw [same,eq], fun j hj => by
        rcases List.mem_cons.mp hj with rfl | t
        · exact same
        · exact rest j t⟩
    left
    cases e : b.testBit i <;> cases f : a.testBit i <;> simp_all

def enough : Nat → Nat → Bool
  | 0, _ => true
  | d+1, a => a != 0 && enough d (a &&& (a-1))

theorem sparse (n d a : Nat) (bound : a < 2^n) (cert : enough d a = true) :
    d ≤ weight (List.range n) a := by
  induction d generalizing a with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    simp only [enough, Bool.and_eq_true, bne_iff_ne] at cert
    let b := a &&& (a-1)
    have lt : b < a := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    have rest := ih b (by omega) cert.2
    have sub : ∀ i, b.testBit i = true → a.testBit i = true := by
      intro i h
      simp only [b,Nat.testBit_and,Bool.and_eq_true] at h
      exact h.1
    rcases diff (List.range n) a b sub with strict | ⟨_,eq⟩
    · omega
    have same : b = a := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases inside : i < n
      · exact eq i (List.mem_range.mpr inside)
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (show b < 2^i by omega),Nat.testBit_lt_two_pow (show a < 2^i by omega)]
    omega

theorem packBound (m : Model) (n : Nat) (d : Nat) (no : m.cover = false)
    (cert : m.cols.all (fun a => decide (a < 2^n) && enough d a) = true)
    (xs : List Nat) (sub : xs.Sublist m.cols) (ok : satisfies m xs = true) :
    d * xs.length ≤ (List.range n).length := by
  let is := List.range n
  simp [satisfies,no] at ok
  have h : ∀ ys : List Nat, ys ⊆ m.cols → separate ys = true →
      d * ys.length ≤ weight is (unionRows ys) := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro inc good
      simp only [separate, Bool.and_eq_true,beq_iff_eq] at good
      have pair := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp cert a (inc (by simp)))
      have w : d ≤ weight is a := sparse n d a (of_decide_eq_true pair.1) pair.2
      have rest := ih (fun _ h => inc (List.mem_cons_of_mem _ h)) good.2
      have eq := addWeight is a (unionRows ys)
      rw [good.1,zero] at eq
      simp only [unionRows,List.length_cons,Nat.mul_succ]
      omega
  exact Nat.le_trans (h xs sub.subset ok) (cap _ _)

end ORProof.BinaryRows

namespace ORProof.BinaryRows
open Lean

/-- Restricted text reader. Every row, objective, bound and coefficient must
    be present in one of the two homogeneous unit-incidence forms. -/
def decode (raw : String) : Except String Model := do
  unless raw.utf8ByteSize ≤ 5000000 do throw "size"
  let mut stage := 0
  let mut cover := false
  let mut obj := ""
  let mut rows : Std.HashMap String Nat := {}
  let mut cols : Array Nat := #[]
  let mut names : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let mut rhs := 0
  let mut rhsName := ""
  let mut bound := 0
  let mut boundName := ""
  for ln in (raw.splitOn "\n").toArray do
    if ln.isEmpty then continue
    if stage == 0 && ln == "* ENCODING=ISO-8859-1" then continue
    let fields := (ln.splitOn " ").filter (· != "")
    match stage, fields with
    | 0, ["NAME",_] => stage := 1
    | 1, ["ROWS"] => stage := 2
    | 2, ["N",k] => obj := k; stage := 3
    | 3, ["COLUMNS"] =>
      if rows.isEmpty then throw "no rows"
      stage := 4
    | 3, [tag,k] =>
      if rows.isEmpty then cover := tag == "G"
      unless tag == (if cover then "G" else "L") && k != obj && !rows.contains k do
        throw "row declaration"
      rows := rows.insert k rows.size
    | 4, [_,"'MARKER'","'INTORG'"] => stage := 5
    | 5, [_,"'MARKER'","'INTEND'"] =>
      if cols.isEmpty then throw "no columns"
      stage := 6
    | 5, [x,k,v] =>
      if k == obj then
        unless v == (if cover then "1" else "-1") && !seen.contains x do throw "objective"
        seen := seen.insert x
        names := names.push x
        cols := cols.push 0
      else
        let some i := rows[k]? | throw "row"
        unless v == "1" && names.back? == some x do throw "coefficient"
        let a := cols.back!
        if a.testBit i then throw "duplicate entry"
        cols := cols.set! (cols.size-1) (a ||| (1 <<< i))
    | 6, ["RHS"] => stage := 7
    | 7, ["BOUNDS"] =>
      unless rhs == rows.size do throw "missing rhs"
      stage := 8
    | 7, [group,k,"1"] =>
      if rhs == 0 then rhsName := group
      unless group == rhsName && rows[k]? == some rhs do throw "rhs"
      rhs := rhs + 1
    | 8, ["ENDATA"] =>
      unless bound == cols.size do throw "missing bound"
      stage := 9
    | 8, ["UP",group,x,"1"] =>
      if bound == 0 then boundName := group
      unless group == boundName && names[bound]? == some x do throw "upper bound"
      bound := bound + 1
    | _, _ => throw s!"unsupported record at stage {stage}"
  unless stage == 9 do throw "incomplete"
  return ⟨cover,rows.size,cols.toList⟩

elab "readBinaryRows " "[" raw:str,* "]" : term => do
  match decode (String.join (raw.getElems.toList.map (·.getString))) with
  | .ok m => return toExpr m
  | .error msg => throwError msg
end ORProof.BinaryRows

namespace ORProof.BinaryRows
theorem join (p : Nat → Bool) (xs : List Nat) (n : Nat)
    (h : (xs.take n).all p = true) (t : (xs.drop n).all p = true) :
    xs.all p = true := by
  have both : (xs.take n ++ xs.drop n).all p = true := by rw [List.all_append,h,t]; rfl
  simpa using both
end ORProof.BinaryRows
