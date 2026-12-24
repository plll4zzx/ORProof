/- A separate restricted MPS elaborator for natural coefficients and mixed domains.
   A point is a vector of numerators with a common positive denominator.
   Only marked coordinates have to be multiples of that denominator. -/
namespace ORProof.MixedNat
open Lean

structure Row where
  coeff : List Nat
  rhs : Nat
  equality : Bool
  deriving ToExpr

structure Model where
  domains : List (Bool × Bool)
  cost : List Nat
  rows : List Row
  deriving ToExpr

def dot : List Nat → List Nat → Nat
  | a :: cs, b :: xs => a*b + dot cs xs
  | _, _ => 0

def domain (d : Nat) : List (Bool × Bool) → List Nat → Bool
  | [], [] => true
  | (marked,cap) :: cs, x :: xs =>
    (!marked || x % d == 0) && (!cap || decide (x ≤ d)) && domain d cs xs
  | _, _ => false

def holds (x : List Nat) (d : Nat) (r : Row) : Bool :=
  decide (r.rhs*d ≤ dot r.coeff x) && (!r.equality || dot r.coeff x == r.rhs*d)

def feasible (m : Model) (x : List Nat) (d : Nat) :=
  decide (0 < d) && domain d m.domains x && m.rows.all (holds x d)

def below : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && below as bs
  | _, _ => false

theorem mono {a b : List Nat} (h : below a b = true) (x : List Nat) :
    dot a x ≤ dot b x := by
  induction a generalizing b x with
  | nil => simp [dot]
  | cons u us ih =>
    cases b with
    | nil => simp [below] at h
    | cons v vs =>
      simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
      cases x with
      | nil => simp [dot]
      | cons z zs => exact Nat.add_le_add (Nat.mul_le_mul_right z h.1) (ih h.2 zs)

theorem lower (m : Model) (z : Nat)
    (cert : z = 0 ∨ m.rows.any (fun r => r.rhs == z && below r.coeff m.cost) = true)
    (x : List Nat) (d : Nat) (ok : feasible m x d = true) :
    z*d ≤ dot m.cost x := by
  rcases cert with zero | h
  · simp [zero]
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr
  rw [← e.1]
  exact Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp g).1) (mono e.2 x)

private abbrev Tokens := List String
private def splitAtTag (xs : List Tokens) (tag : String) :
    Except String (List Tokens × List Tokens) := do
  let (a,b) := xs.span (· != [tag])
  if b.isEmpty then throw s!"missing {tag}"
  return (a,b.drop 1)

private def insertEntries (labels : List String) (entries : List (String × Nat))
    (items : Tokens) : Except String (List (String × Nat)) := do
  let pairs ← match items with
    | [k,v] => pure [(k,v)]
    | [k,v,j,w] => pure [(k,v),(j,w)]
    | _ => throw "entry syntax"
  let mut a := entries
  for (name,val) in pairs do
    let some n := val.toNat? | throw "expected natural"
    unless labels.contains name && (a.lookup name).isNone do throw "unknown or duplicate entry"
    a := (name,n) :: a
  return a

def decode (raw : String) : Except String Model := do
  unless raw.utf8ByteSize ≤ 131072 do throw "oversized mixed MPS"
  let mut lines := []
  for line in (raw.replace "\r\n" "\n").splitOn "\n" do
    unless line.toList.all (fun c => 32 ≤ c.toNat && c.toNat ≤ 126) do throw "non-ASCII"
    let fields := (line.splitOn " ").filter (· != "")
    if fields.isEmpty then continue
    if line.startsWith "*" then throw "unsupported comments"
    if line.startsWith " " then
      if fields.length == 1 || lines.isEmpty then throw "bad indentation"
    else if !lines.isEmpty && fields.length != 1 then throw "bad header"
    lines := fields :: lines
  let ["NAME",_] :: ["ROWS"] :: body := lines.reverse | throw "expected NAME and ROWS"
  let (rs,body) ← splitAtTag body "COLUMNS"
  let (matrix,body) ← splitAtTag body "RHS"
  let (rhs,body) ← splitAtTag body "BOUNDS"
  let (bounds,rest) ← splitAtTag body "ENDATA"
  unless rest.isEmpty do throw "after ENDATA"
  let mut labels := []
  let mut obj := ""
  let mut constraints := []
  for r in rs do
    let [tag,k] := r | throw "row syntax"
    if labels.contains k then throw "duplicate row"
    labels := k :: labels
    match tag with
    | "N" =>
      if obj != "" then throw "multiple objectives"
      obj := k
    | "G" | "E" => constraints := (k,tag == "E") :: constraints
    | _ => throw "unsupported row"
  unless obj != "" && !constraints.isEmpty do throw "empty problem"
  let mut cols : List (String × Bool × List (String × Nat)) := []
  let mut marked := false
  for row in matrix do
    match row with
    | [_, "'MARKER'", "'INTORG'"] =>
      if marked then throw "nested marker"
      marked := true
    | [_, "'MARKER'", "'INTEND'"] =>
      unless marked do throw "stray marker"
      marked := false
    | _ :: "'MARKER'" :: _ => throw "marker syntax"
    | name :: items =>
      if cols.head?.map Prod.fst != some name then
        if (cols.lookup name).isSome then throw "split column"
        cols := (name,marked,[]) :: cols
      let some (_,flag,es) := cols.head? | throw "column"
      unless flag == marked do throw "changed domain"
      cols := (name,flag,← insertEntries labels es items) :: cols.drop 1
    | [] => throw "empty record"
  if marked || cols.isEmpty then throw "missing columns or end marker"
  let mut vec := ""
  let mut limits := []
  for row in rhs do
    let name :: items := row | throw "RHS"
    if vec != "" && vec != name then throw "multiple vectors"
    vec := name
    limits ← insertEntries labels limits items
  if (limits.lookup obj).isSome then throw "objective offset"
  let mut group := ""
  let mut caps : List String := []
  for row in bounds do
    let ["UP",g,x,"1"] := row | throw "bound syntax"
    if group != "" && group != g then throw "multiple bounds"
    group := g
    if (cols.lookup x).isNone || caps.contains x then throw "unknown or duplicate bound"
    caps := x :: caps
  let ordered := cols.reverse
  for (k,flag,_) in ordered do
    if flag && !caps.contains k then throw "missing binary bound"
  let coefficients := fun k => ordered.map fun c => (c.2.2.lookup k).getD 0
  return ⟨ordered.map (fun c => (c.2.1,caps.contains c.1)), coefficients obj,
    constraints.reverse.map fun (k,eq) => ⟨coefficients k,(limits.lookup k).getD 0,eq⟩⟩

elab "readMixedNat " raw:str : term => do
  match decode raw.getString with
  | .ok m => return toExpr m
  | .error msg => throwError msg

end ORProof.MixedNat
