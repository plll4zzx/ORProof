/- Independent reading of nonnegative integer MPS. The input retains the
   original row directions and column domains until the proved lowering. -/
namespace ORProof.SparseInput

open Lean ORProof.SparseScale ORProof.ImpliedBox

-- Column label, integer marker, explicit binary upper bound.
abbrev Column := String × Bool × Bool
inductive Sense where
  | le | ge | eq
  deriving ToExpr

def token : Sense → String
  | .le => "L"
  | .ge => "G"
  | .eq => "E"

abbrev Rule := String × Sense × Form

structure Source where
  name : String
  columns : List Column
  objective : String
  cost : Form
  rules : List Rule
  deriving ToExpr

def layout (s : Source) :=
  (s.name, s.columns, s.objective, s.rules.map fun r => (r.1, token r.2.1))

def negative (f : Form) : Form :=
  (f.1, f.2.map fun (j, n, d, a) => (j, -n, d, -a))

def orient (r : Rule) : List Form :=
  match r.2.1 with
  | .le => [r.2.2]
  | .ge => [negative r.2.2]
  | .eq => [r.2.2, negative r.2.2]

def cap (i : Nat) : Form := (1, [(0,-1,1,-1), (i,1,1,1)])

def extra (i : Nat) : List Column → List Form
  | [] => []
  | c :: cs => if c.2.2 then cap i :: extra (i+1) cs else extra (i+1) cs

def lower (s : Source) : Model :=
  ⟨s.columns.length, s.cost, s.rules.flatMap orient ++ extra 1 s.columns⟩

def satisfies (x : Point) (r : Rule) : Prop :=
  match r.2.1 with
  | .le => numerator x r.2.2.2 ≤ 0
  | .ge => 0 ≤ numerator x r.2.2.2
  | .eq => numerator x r.2.2.2 = 0

def bounds (x : Point) (i : Nat) : List Column → Prop
  | [] => True
  | c :: cs => (c.2.2 = true → x i ≤ 1) ∧ bounds x (i+1) cs

def allowed (s : Source) (x : Point) :=
  x 0 = 1 ∧ (∀ j, 0 ≤ x j) ∧ (∀ r ∈ s.rules, satisfies x r) ∧ bounds x 1 s.columns

def best (s : Source) (x : Point) :=
  allowed s x ∧ ∀ y, allowed s y → numerator x s.cost.2 ≤ numerator y s.cost.2

theorem signedRow (x : Point) (f : Form) :
    denom (negative f).2 = denom f.2 ∧ numerator x (negative f).2 = -numerator x f.2 := by
  rcases f with ⟨s, ts⟩
  induction ts with
  | nil => simp [negative, denom, numerator]
  | cons t ts ih =>
    obtain ⟨j,n,d,a⟩ := t
    simp only [negative] at ih
    simp only [negative, List.map_cons, numerator, denom, ih.1, ih.2, Int.neg_mul, Int.mul_neg, true_and]
    omega

theorem oriented (x : Point) (r : Rule) :
    (∀ f ∈ orient r, numerator x f.2 ≤ 0) ↔ satisfies x r := by
  obtain ⟨name, kind, f⟩ := r
  cases kind <;> simp [orient, satisfies, (signedRow x f).2] <;> omega

theorem caps (x : Point) (hx : x 0 = 1) (i : Nat) (cs : List Column) :
    (∀ f ∈ extra i cs, numerator x f.2 ≤ 0) ↔ bounds x i cs := by
  induction cs generalizing i with
  | nil => simp [extra, bounds]
  | cons c cs ih =>
    simp only [extra, bounds]
    split
    · rename_i h
      simp only [List.forall_mem_cons, ih, h, forall_const, cap, numerator, denom, hx]
      simp
      omega
    · rename_i h
      rw [ih]
      simp [h]

theorem correspondence {s : Source} {m : Model} (eq : lower s = m) (x : Point) :
    allowed s x ↔ feasible m x := by
  subst m
  simp only [feasible, lower, List.mem_append, List.mem_flatMap, allowed]
  constructor
  · rintro ⟨hx, hn, hr, hb⟩
    refine ⟨hx, hn, ?_⟩
    intro f hf
    rcases hf with ⟨r, mem, hm⟩ | hm
    · exact (oriented x r).mpr (hr r mem) f hm
    · exact (caps x hx _ _).mpr hb f hm
  · rintro ⟨hx, hn, all⟩
    exact ⟨hx, hn, fun r mem => (oriented x r).mp (fun f hm => all f (.inl ⟨r, mem, hm⟩)),
      (caps x hx _ _).mp (fun f hm => all f (.inr hm))⟩

theorem originalBest {s : Source} {m : Model} (eq : lower s = m) (x : Point) :
    best s x ↔ optimal m (fun _ => True) x := by
  subst m
  simp only [best, optimal, correspondence (s := s) rfl, betterEq, lower, true_and, true_implies]

/- The decoder below runs during elaboration. Only the decoded data,
   correspondence and consequences are kernel statements. -/
private abbrev Tokens := List String
private abbrev Scalar := Int × Nat
private abbrev Entries := List (String × Scalar)

private def digits (s : String) : Bool :=
  0 < s.length && s.length ≤ 16 && s.toList.all Char.isDigit

private def decimal (s : String) : Except String Scalar := do
  let neg := s.startsWith "-"
  let body := if neg then s.drop 1 else s
  let (whole, frac) ← match body.splitOn "." with
    | [a] => pure (a, "")
    | [a,b] => if digits b then pure (a,b) else throw "bad fraction"
    | _ => throw "expected fixed decimal"
  unless digits whole do throw "bad integer part"
  let some a := (whole ++ frac).toNat? | throw "bad decimal"
  let d := 10 ^ frac.length
  let g := Nat.gcd a d
  let n : Int := a / g
  return (if neg then -n else n, d / g)

private def pairs (xs : Tokens) : Except String Entries := do
  match xs with
  | [a,x] => return [(a, ← decimal x)]
  | [a,x,b,y] => return [(a, ← decimal x), (b, ← decimal y)]
  | _ => throw "expected one or two row/value pairs"

private def records (raw : String) : Except String (List Tokens) := do
  unless raw.utf8ByteSize ≤ 65536 do throw "oversized source"
  let mut lines := []
  for line in (raw.replace "\r\n" "\n").splitOn "\n" do
    unless line.toList.all (fun c => 32 ≤ c.toNat && c.toNat ≤ 126) do
      throw "expected printable ASCII"
    let fields := (line.splitOn " ").filter (· != "")
    if fields.isEmpty then continue
    if line.startsWith "*" then
      let key := ((line.drop 1).trim.toUpper.splitOn " ").headD ""
      if key.startsWith "SENSE" || key.startsWith "OBJSENSE" then throw "objective sense comment"
      continue
    if line.startsWith " " then
      if fields.length == 1 || lines.isEmpty then throw "bad indentation"
    else if !lines.isEmpty then
      unless fields.length == 1 && ["ROWS","COLUMNS","RHS","BOUNDS","ENDATA"].contains
          (fields.headD "") do throw "unrecognized section"
    lines := fields :: lines
  return lines.reverse

private def takeUntil (lines : List Tokens) (tag : String) :
    Except String (List Tokens × List Tokens) := do
  let (rows, tail) := lines.span (· != [tag])
  if tail.isEmpty then throw s!"missing {tag}"
  return (rows, tail.drop 1)

private def merge (names : List String) (es : Entries) (xs : Tokens) : Except String Entries := do
  let mut result := es
  for (key, val) in ← pairs xs do
    unless names.contains key && (result.lookup key).isNone do throw "unknown or repeated entry"
    result := (key, val) :: result
  return result

private def scaled (values : List (Nat × Scalar)) : Form :=
  let s := values.foldl (fun d v => Nat.lcm d v.2.2) 1
  (s, values.map fun (i,n,d) => (i,n,d,n * (↑(s / d) : Int)))

def decode (raw : String) : Except String Source := do
  let ["NAME", title] :: ["ROWS"] :: body ← records raw | throw "expected NAME, ROWS"
  let (rows, body) ← takeUntil body "COLUMNS"
  let (matrix, body) ← takeUntil body "RHS"
  let (rhs, body) ← takeUntil body "BOUNDS"
  let (domains, tail) ← takeUntil body "ENDATA"
  unless tail.isEmpty do throw "after ENDATA"
  let mut labels := []
  let mut objective := ""
  let mut rules : List (String × Sense) := []
  for row in rows do
    let [kind, name] := row | throw "row declaration"
    if labels.contains name then throw "duplicate row"
    labels := name :: labels
    match kind with
    | "N" =>
      unless objective == "" do throw "multiple objectives"
      objective := name
    | "L" => rules := (name, .le) :: rules
    | "G" => rules := (name, .ge) :: rules
    | "E" => rules := (name, .eq) :: rules
    | _ => throw "unknown row direction"
  if objective == "" then throw "missing objective"
  let mut cols : List (String × Bool × Entries) := []
  let mut marked := false
  for item in matrix do
    match item with
    | [_, "'MARKER'", "'INTORG'"] =>
      if marked then throw "nested integer marker"
      marked := true
    | [_, "'MARKER'", "'INTEND'"] =>
      unless marked do throw "stray integer marker"
      marked := false
    | _ :: "'MARKER'" :: _ => throw "malformed marker"
    | x :: xs =>
      if cols.head?.map Prod.fst != some x then
        if (cols.lookup x).isSome then throw "split column"
        cols := (x, marked, []) :: cols
      let some (_, flag, es) := cols.head? | throw "empty column"
      unless flag == marked do throw "mixed integrality"
      cols := (x, marked, ← merge labels es xs) :: cols.drop 1
    | [] => throw "empty record"
  if marked || cols.isEmpty then throw "missing INTEND or columns"
  let mut vector := ""
  let mut offsets : Entries := []
  for item in rhs do
    let name :: xs := item | throw "empty RHS"
    unless vector == "" || vector == name do throw "multiple RHS"
    vector := name
    offsets ← merge labels offsets xs
  let mut group := ""
  let mut types : List (String × Bool) := []
  for item in domains do
    let [kind, key, x, val] := item | throw "bound syntax"
    unless group == "" || group == key do throw "multiple bound sets"
    group := key
    let some (integer, _) := cols.lookup x | throw "unknown column"
    if (types.lookup x).isSome then throw "duplicate bound"
    unless (kind == "LI" && val == "0") || (integer && kind == "UP" && val == "1") do
      throw "expected integer lower zero or marked binary upper one"
    types := (x, kind == "UP") :: types
  let ordered := cols.reverse
  let mut columns := []
  for (x, flag, _) in ordered do
    let some binary := types.lookup x | throw "missing integer domain"
    columns := (x, flag, binary) :: columns
  let form := fun name =>
    let (n,d) := (offsets.lookup name).getD (0,1)
    let terms := ordered.zipIdx.filterMap fun ((_, _, es), j) =>
      (es.lookup name).map (fun v => (j+1, v))
    scaled ((0,-n,d) :: terms)
  return ⟨title, columns.reverse, objective, form objective,
    rules.reverse.map fun (name,kind) => (name, kind, form name)⟩

elab "readSparseMps " raw:str : term => do
  match decode raw.getString with
  | .ok s => return toExpr s
  | .error msg => throwError "invalid sparse MPS: {msg}"

end ORProof.SparseInput
