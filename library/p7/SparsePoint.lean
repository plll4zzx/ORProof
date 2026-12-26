import Lean
import Std.Internal.Rat

/- Diagnostic replay of one sparse point. No optimizer, floating-point tolerance,
   external solver or proof of the decoder. Omitted solution coordinates are zero. -/
namespace ORProof.SparsePoint
open Std.Internal

abbrev Check := Except String
abbrev Map (α : Type) := Std.HashMap String α

def number (s : String) : Check Rat := do
  if s.length > 80 then throw "long numeral"
  let e := (s.toLower.splitOn "e")
  if e.length > 2 then throw "invalid exponent"
  if let [_,power] := e then
    let some n := (power.dropWhile (· == '+')).toInt? | throw "invalid exponent"
    if n.natAbs > 64 then throw "large exponent"
  let .ok (.num a) := Lean.Json.parse s | throw s!"invalid number {s}"
  return mkRat a.mantissa (10 ^ a.exponent)

def words (s : String) := (s.trim.splitOn " ").filter (!·.isEmpty)

def solution (text : String) : Check (Rat × Map Rat) := do
  let first :: rest := text.trim.splitOn "\n" | throw "empty solution"
  let ["=obj=", raw] := words first | throw "missing objective"
  let mut point : Map Rat := {}
  for line in rest do
    if line.trim.isEmpty then continue
    let [key, v] := words line | throw "solution entry"
    if point.contains key then throw s!"duplicate coordinate {key}"
    point := point.insert key (← number v)
  return (← number raw, point)

def pairs : List String → Check (List (String × Rat))
  | [r,a] => do return [(r,← number a)]
  | [r,a,s,b] => do return [(r,← number a),(s,← number b)]
  | _ => throw "expected one or two row/value pairs"

def relation (kind : String) (lhs rhs : Rat) : Prop :=
  (kind = "E" ∧ lhs = rhs) ∨ (kind = "G" ∧ rhs ≤ lhs) ∨ (kind = "L" ∧ lhs ≤ rhs)

def satisfies (kind : String) (lhs rhs : Rat) : Bool :=
  (kind == "E" && decide (lhs = rhs)) || (kind == "G" && decide (rhs ≤ lhs)) ||
  (kind == "L" && decide (lhs ≤ rhs))

theorem reflects (kind : String) (lhs rhs : Rat) :
    satisfies kind lhs rhs = true ↔ relation kind lhs rhs := by
  simp [satisfies,relation,or_assoc]

def checkRows (xs : List (String × String)) (lhs rhs : Map Rat) : Bool :=
  xs.all fun (r,k) => satisfies k (lhs.getD r 0) (rhs.getD r 0)

theorem rowsReflect (xs : List (String × String)) (lhs rhs : Map Rat) :
    checkRows xs lhs rhs = true ↔
    ∀ p ∈ xs, relation p.2 (lhs.getD p.1 0) (rhs.getD p.1 0) := by
  simp [checkRows, List.all_eq_true, reflects]

/- Undirected capacitated design with one source and positive demand at
   every other vertex per commodity. Recover identities from column incidence,
   without trusting city names or variable order. -/
abbrev Incidence := Map (List (String × Rat))
abbrev Arc := String × String × String
abbrev Design := String × String × String × Nat × Nat

structure Network where
  n : Nat
  demand : Array Nat
  offers : Array (List (Nat × Nat))
  deriving Inhabited

def decodeNetwork (rows : Map String) (rhs : Map Rat) (columns : Map Bool)
    (upper : Map Rat) (terms : Incidence) (prices : Map Rat) (scale : Nat) : Check Network := do
  let mut arcs : Array Arc := #[]
  let mut designs : Array Design := #[]
  let mut tails : Map (List String) := {}
  let mut neighbours : Map (List String) := {}
  for (c,integer) in columns do
    let mut eqs : List (String × Rat) := []
    let mut caps : List (String × Rat) := []
    let mut groups : List (String × Rat) := []
    for entry in terms.getD c [] do
      match rows[entry.1]? with
      | some "E" => eqs := entry :: eqs
      | some "L" => caps := entry :: caps
      | some "G" => groups := entry :: groups
      | _ => throw "unrecognized row"
    if integer then
      let [(g,h)] := groups | throw "one design group required"
      let [(a,p),(b,q)] := caps | throw "two capacity rows required"
      if !eqs.isEmpty || h != -1 || p != q || !(p < 0) || !p.isInt then
        throw "invalid design column"
      let price := prices.getD c 0 * mkRat (Int.ofNat scale) 1
      designs := designs.push (g,a,b,p.num.natAbs,price.num.toNat)
    else
      if !groups.isEmpty || upper.contains c then throw "unsupported flow domain"
      let [(a,w)] := caps | throw "one flow capacity required"
      let [(u,p),(v,q)] := eqs | throw "flow endpoints"
      if w != 1 || p != -q || (p != 1 && q != 1) then throw "flow incidence"
      let (i,j) := if p == 1 then (u,v) else (v,u)
      arcs := arcs.push (a,i,j)
      tails := tails.insert i (a :: tails.getD i [])
      neighbours := neighbours.insert i (j :: neighbours.getD i [])
  let mut reverse : Map String := {}
  for (_,a,b,_,_) in designs do
    if reverse.getD a b != b || reverse.getD b a != a then throw "inconsistent reverse arcs"
    reverse := (reverse.insert a b).insert b a
  -- A commodity can omit arcs returning to its own source. Use the opposite
  -- capacity row of each incoming flow to complete that vertex signature.
  for (a,_,v) in arcs do
    let some b := reverse[a]? | throw "missing reverse arc"
    tails := tails.insert v (b :: tails.getD v [])
  let mut vertices : Std.HashMap (List String) Nat := {}
  let mut vertex : Map Nat := {}
  let mut sources : List String := []
  let mut capCount := 0
  let mut groupCount := 0
  -- A vertex has the same set of outgoing capacity rows for every commodity.
  for (r,k) in rows.toList.mergeSort (fun a b => a.1 <= b.1) do
    let v := rhs.getD r 0
    match k with
    | "E" =>
      if !v.isInt || v == 0 then throw "nonzero integer demand required"
      if 0 < v then sources := r :: sources
      let sig := (tails.getD r []).eraseDups.mergeSort
      if sig.isEmpty then throw "missing outgoing arc"
      let i := vertices.getD sig vertices.size
      vertices := vertices.insert sig i
      vertex := vertex.insert r i
    | "L" =>
      if v != 0 then throw "capacity RHS"
      capCount := capCount + 1
    | "G" =>
      if v != -1 then throw "design RHS"
      groupCount := groupCount + 1
    | _ => pure ()
  let n := vertices.size
  if n < 2 || n > 12 || sources.length != n || vertex.size != n*n then
    throw "expected a bounded all-pairs network"
  let mut commodity : Map Nat := {}
  let mut demand := Array.replicate (n*n) 0
  let mut origins : Std.HashSet Nat := {}
  for seed in sources do
    let i := vertex.getD seed n
    if origins.contains i then throw "duplicate source"
    origins := origins.insert i
    let mut todo := [seed]
    let mut reached : Std.HashSet Nat := {}
    let mut balance : Int := 0
    for _ in [:arcs.size+1] do
      let u::rest := todo | break
      todo := rest
      if commodity.contains u then continue
      let j := vertex.getD u n
      if j == n || reached.contains j then throw "inconsistent commodity"
      reached := reached.insert j
      commodity := commodity.insert u i
      let amount := (rhs.getD u 0).num
      if j != i then
        if amount >= 0 then throw "expected negative sink balance"
        demand := demand.set! (i*n+j) amount.natAbs
      balance := balance + amount
      todo := neighbours.getD u [] ++ todo
    if reached.size != n || balance != 0 then throw "commodity balance"
  let mut endpoints : Map (Nat × Nat) := {}
  let mut seen : Std.HashSet (Nat × String) := {}
  for (a,u,v) in arcs do
    let i := commodity.getD u n
    let edge := (vertex.getD u n,vertex.getD v n)
    if i == n || commodity[v]? != some i || edge.1 == edge.2 ||
       endpoints.getD a edge != edge || seen.contains (i,a) then throw "directed arc mismatch"
    endpoints := endpoints.insert a edge
    seen := seen.insert (i,a)
  if endpoints.size != capCount then throw "arc coverage"
  for (a,(_,v)) in endpoints do
    for i in [:n] do
      if i != v && !seen.contains (i,a) then throw "missing commodity arc"
  let mut offers := Array.replicate (n*n) ([] : List (Nat × Nat))
  let mut owner : Map String := {}
  let mut links : Map (Nat × Nat) := {}
  for (g,a,b,capacity,price) in designs do
    let some (i,j) := endpoints[a]? | throw "unknown arc"
    if endpoints[b]? != some (j,i) then throw "capacity pair"
    let edge := (min i j,max i j)
    if owner.getD a g != g || owner.getD b g != g || links.getD g edge != edge then
      throw "inconsistent physical edge"
    owner := (owner.insert a g).insert b g
    links := links.insert g edge
    for idx in [i*n+j,j*n+i] do
      offers := offers.set! idx ((capacity,price) :: offers[idx]!)
  if owner.size != capCount || links.size != groupCount || 2*groupCount != capCount ||
     (links.toList.map Prod.snd).eraseDups.length != groupCount then throw "physical edge coverage"
  return ⟨n,demand,offers⟩

-- T(S,r) prices a tree on S rooted at r. A(C,r) includes its bridge to r.
-- Infinity exceeds the cost of every possible tree.
def priceTrees (net : Network) : Check (Array Nat) := do
  let n := net.n
  let size := 1 <<< n
  let inf := 1 + net.offers.foldl (fun s opts => opts.foldl (fun t a => t+a.2) s) 0
  let mut tree := Array.replicate (size*n) inf
  let mut attach := Array.replicate (size*n) inf
  for mask in [1:size] do
    let mut fwd := 0
    let mut rev := 0
    for i in [:n] do
      if mask.testBit i then
        for j in [:n] do
          if !mask.testBit j then
            fwd := fwd + net.demand[i*n+j]!
            rev := rev + net.demand[j*n+i]!
    let required := max fwd rev
    for r in [:n] do
      if !mask.testBit r then continue
      let children := mask - (1 <<< r)
      let mut best := if children == 0 then 0 else inf
      let mut c := children
      for _ in [:children] do
        if c == 0 then break
        best := min best (tree[(mask-c)*n+r]! + attach[c*n+r]!)
        c := (c-1) &&& children
      tree := tree.set! (mask*n+r) best
    for r in [:n] do
      if mask.testBit r then continue
      let mut best := inf
      for v in [:n] do
        if !mask.testBit v then continue
        let rest := tree[mask*n+v]!
        if rest >= best then continue
        for (capacity,price) in net.offers[r*n+v]! do
          if required <= capacity then best := min best (rest+price)
      attach := attach.set! (mask*n+r) best
  let result := tree.extract ((size-1)*n) (size*n)
  if result.contains inf then throw "no feasible spanning tree"
  if !result.all (· == result[0]!) then throw "inconsistent root costs"
  return result

/- Project a binary MPS onto an explicitly selected four-resource assignment
   problem. The witness supplies column names only. The rows, objective and
   pairwise conflicts are recovered from coefficients, never from names.
   This is a runtime translation check, outside the Lean theorem. -/
def projectFour (witness : String) (rows : Map String) (rhs prices : Map Rat)
    (byRow : Incidence) : Check String := do
  let header :: body := ((witness.splitOn "\n").filter (!·.trim.isEmpty)).map words
    | throw "missing resources"
  let groups := body.toArray
  if header.length != 4 || groups.isEmpty || groups.size > 64 ||
      groups.any (·.length != 4) then throw "expected four columns per group"
  let names := header ++ body.flatten
  if names.eraseDups.length != names.length then throw "overlapping columns"
  if prices.size != 4 || !header.all (fun x => prices[x]? == some 1) then
    throw "objective mismatch"
  let mut owners : Map (Nat × Nat) := {}
  for i in [:groups.size] do
    for j in [:4] do
      owners := owners.insert groups[i]![j]! (i,j)
  let mut assigned : Std.HashSet Nat := {}
  let mut enabled : Std.HashSet (Nat × Nat) := {}
  let mut pairs : Std.HashSet (Nat × Nat × Nat) := {}
  for (r,terms) in byRow do
    let bound := rhs.getD r 0
    if rows[r]? == some "E" && bound == 1 && terms.length == 4 &&
        terms.all (fun t => t.2 == 1) then
      if let some (i,_) := owners[terms.head!.1]? then
        if terms.all (fun t => groups[i]!.contains t.1) then
          assigned := assigned.insert i
    if rows[r]? != some "L" || bound != 0 then continue
    let [(resource,a)] := terms.filter (fun t => t.2 < 0) | continue
    if a != -1 || !header.contains resource then continue
    -- Dropping other nonnegative terms weakens this row. A second negative
    -- coefficient would invalidate both the single and pair implications.
    let mut use : List Nat := []
    let j := header.idxOf resource
    for (x,b) in terms do
      if b != 1 then continue
      if let some (i,k) := owners[x]? then
        if k != j then continue
        enabled := enabled.insert (i,j)
        for h in use do
          pairs := pairs.insert (min i h,max i h,j)
        use := i :: use
  if assigned.size != groups.size then throw "missing exact assignment"
  if enabled.size != 4*groups.size then throw "missing activation link"
  let mut args := "p:Four"
  let mut conditions := ["binary(p)"]
  for i in [:groups.size] do
    args := args ++ s!",e{i}:Four"
    conditions := s!"single(e{i},p)" :: conditions
  for i in [:groups.size] do
    for h in [:i] do
      if [0,1,2,3].all (fun j => pairs.contains (h,i,j)) then
        conditions := s!"apart(e{h},e{i},p)" :: conditions
  let premise := conditions.tail.foldl (fun acc t => t ++ " and (" ++ acc ++ ")") conditions.head!
  return s!"theorem projected({args}) when {premise} = 4 <= total(p) by"

/- In the abstract model a column consists of its membership in each of
   three rows and its value at an arbitrary nonnegative integer point. -/
structure PackingColumn where
  a : Bool
  b : Bool
  c : Bool
  value : Nat

def shared (x : PackingColumn) : Bool :=
  (x.a && x.b) || (x.b && x.c) || (x.a && x.c)

def load (select : PackingColumn → Bool) (xs : List PackingColumn) : Nat :=
  (xs.map (fun x => if select x then x.value else 0)).sum

theorem coverage (xs : List PackingColumn) :
    2 * load shared xs ≤ load PackingColumn.a xs + load PackingColumn.b xs +
      load PackingColumn.c xs := by
  induction xs with
  | nil => simp [load]
  | cons x xs ih =>
    rcases x with ⟨a,b,c,n⟩
    unfold load at *
    simp [shared] at ih
    cases a <;> cases b <;> cases c <;>
      simp [shared] <;> omega

theorem trianglePacking (xs : List PackingColumn)
    (ha : load PackingColumn.a xs ≤ 1) (hb : load PackingColumn.b xs ≤ 1)
    (hc : load PackingColumn.c xs ≤ 1) : load shared xs ≤ 1 := by
  have h := coverage xs
  omega

structure Triangle where
  weight : Rat
  sources : List String

def parseDual (file : String) : Check (Rat × Map Rat × Array Triangle) := do
  let mut ordinary := #[]
  let mut cuts := #[]
  for line in file.splitOn "\n" do
    if let ["=triangle=",v,i,j,k] := words line then
      let w ← number v
      if !w.isInt || w ≥ 0 then throw "invalid triangle weight"
      if i == j || i == k || j == k then throw "repeated triangle source"
      cuts := cuts.push (Triangle.mk w [i,j,k])
    else ordinary := ordinary.push line
  let (k,y) ← solution (String.intercalate "\n" ordinary.toList)
  return (k,y,cuts)

def applyTriangles (cuts : Array Triangle) (rows : Map String) (rhs lower : Map Rat)
    (sources : Map (List String)) (initial : Map Rat) : Check (Map Rat × Rat) := do
  let mut sums := initial
  let mut offset : Rat := 0
  for cut in cuts do
    let mut counts : Map Nat := {}
    for r in cut.sources do
      if !(rows[r]? == some "E" || rows[r]? == some "L") || rhs.getD r 0 != 1 then
        throw "expected unit packing row"
      for j in sources.getD r [] do
        if lower.getD j 0 < 0 then throw "negative packing domain"
        counts := counts.insert j (counts.getD j 0 + 1)
    let mut used := false
    for (j,n) in counts do
      if n ≥ 2 then
        sums := sums.insert j (sums.getD j 0 + cut.weight)
        used := true
    if !used then throw "empty triangle"
    offset := offset + cut.weight
  return (sums,offset)

/- For minimization, y*A*x ≥ y*b. Complete the inequality by
   minimizing each residual (k*c - y*A) over its variable bounds.
   This executable check trusts the MPS decoder and the accumulator. -/
def dualBound (k offset : Rat) (weights sums : Map Rat) (rows : Map String)
    (rhs prices lower upper : Map Rat) (columns : Map Bool) : Check String := do
  if !k.isInt || k ≤ 0 then throw "positive integer scale required"
  let mut b : Rat := offset
  for (r,w) in weights do
    let some kind := rows[r]? | throw "unknown weighted row"
    if !w.isInt || !(kind == "E" || (kind == "L" && w ≤ 0) || (kind == "G" && w ≥ 0)) then
      throw "invalid multiplier"
    b := b + w * rhs.getD r 0
  for (j,isInt) in columns do
    let c := prices.getD j 0
    if !isInt || !c.isInt then throw "integer model required"
    let a := k*c - sums.getD j 0
    if a < 0 then
      let some u := upper[j]? | throw "missing residual upper bound"
      b := b + a*u
    else
      b := b + a*lower.getD j 0
  if !b.isInt then throw "nonintegral scaled bound"
  let z := -((-b.num) / k.num)
  return s!" scale={k} weighted={weights.size} bound={b} integer_lower={z}"

/- Sparse integer rows in declaration order. A G row is negated, E can be
   used with either sign in the final dual. Each derived row is an L row. -/
private structure IntRow where
  terms : List (String × Int)
  rhs : Int
  equality : Bool

private def exactInt (v : Rat) : Check Int := do
  if !v.isInt then throw "integer coefficients and bounds required"
  return v.num

private def indexOfToken (s : String) : Check Nat :=
  match s.toNat? with
  | some i => .ok i
  | none => .error "expected nonnegative index"

private def takeRow (base : Array String) (derived : Array IntRow)
    (rows : Map String) (rhs : Map Rat) (incidence : Incidence) (i : Nat) : Check IntRow := do
  if let some r := base[i]? then
    let some kind := rows[r]? | throw "missing base row"
    let sign : Int := if kind == "G" then -1 else 1
    let mut terms := []
    for (j,a) in incidence.getD r [] do
      terms := (j,sign * (← exactInt a)) :: terms
    return ⟨terms,sign * (← exactInt (rhs.getD r 0)),kind == "E"⟩
  let some row := derived[i-base.size]? | throw "forward or unknown cut reference"
  return row

private def halfRow (sources : List IntRow) (up : Std.HashSet String)
    (lower upper : Map Rat) : Check IntRow := do
  let mut total : Map Int := {}
  let mut b := 0
  for row in sources do
    b := b + row.rhs
    for (j,a) in row.terms do total := total.insert j (total.getD j 0 + a)
  let mut used := 0
  let mut terms := []
  for (j,a) in total do
    let mut v := a
    if a % 2 != 0 then
      if up.contains j then
        let some hi := upper[j]? | throw "missing upper adjustment"
        v := v + 1
        b := b + (← exactInt hi)
        used := used + 1
      else
        v := v - 1
        b := b - (← exactInt (lower.getD j 0))
    if v != 0 then terms := (j,v/2) :: terms
  if used != up.size then throw "unused upper adjustment"
  return ⟨terms,b/2,false⟩

private def roundingBound (file : String) (base cols : Array String) (rows : Map String)
    (rhs prices lower upper : Map Rat) (columns : Map Bool) (incidence : Incidence) :
    Check String := do
  let header :: lines := file.trim.splitOn "\n" | throw "missing scale"
  let some k := header.toInt? | throw "invalid scale"
  if k ≤ 0 then throw "positive scale required"
  let mut derived := #[]
  let mut weights : Std.HashSet Nat := {}
  let mut price : Map Int := {}
  let mut b : Int := 0
  for line in lines do
    match words line with
    | "cut" :: size :: ids =>
      if !weights.isEmpty then throw "late cut"
      let n ← indexOfToken size
      if n == 0 || n > ids.length then throw "invalid source count"
      let mut sources := []
      for token in ids.take n do
        sources := (← takeRow base derived rows rhs incidence (← indexOfToken token)) :: sources
      let mut up : Std.HashSet String := {}
      for token in ids.drop n do
        let some name := cols[← indexOfToken token]? | throw "invalid upper index"
        if up.contains name then throw "duplicate upper adjustment"
        up := up.insert name
      derived := derived.push (← halfRow sources up lower upper)
    | ["weight",key,value] =>
      let i ← indexOfToken key
      let some w := value.toInt? | throw "invalid weight"
      let row ← takeRow base derived rows rhs incidence i
      if weights.contains i || w == 0 || (w < 0 && !row.equality) then throw "invalid row multiplier"
      weights := weights.insert i
      b := b - w * row.rhs
      for (j,a) in row.terms do price := price.insert j (price.getD j 0 + w*a)
    | _ => throw "invalid rounding proof"
  for (j,integer) in columns do
    if !integer then throw "noninteger column"
    let a := k * (← exactInt (prices.getD j 0)) + price.getD j 0
    let some u := upper[j]? | throw "missing upper bound"
    let v ← exactInt (if a < 0 then u else lower.getD j 0)
    b := b + a*v
  return s!" scale={k} weighted={weights.size} bound={b} integer_lower={-((-b)/k)} cuts={derived.size}"

def replay (model sol : String) (opening : Option (Nat × Nat)) (network := false) (projection : Option String := none)
    (dual : Option String := none) (rounding : Option String := none) : Check String := do
  let (claimed,x) ← solution sol
  let (factor,weights,cuts) ← match dual with
    | none => pure (0, ({} : Map Rat), #[])
    | some file => parseDual file
  let mut sources : Map (List String) := {}
  for cut in cuts do
    for r in cut.sources do sources := sources.insert r []
  let mut sums : Map Rat := {}
  let mut stage := "start"
  let mut rows : Map String := {}
  let mut lhs : Map Rat := {}
  let mut rhs : Map Rat := {}
  let mut columns : Map Bool := {}
  let mut previous := ""
  let mut seen : Std.HashSet String := {}
  let mut lower : Map Rat := {}
  let mut upper : Map Rat := {}
  let mut marked := false
  let mut obj := ""
  let mut group := ""
  let mut nnz := 0
  let mut incidence : Incidence := {}
  let mut prices : Map Rat := {}
  let mut base := #[]
  let mut cols := #[]
  for line in model.splitOn "\n" do
    if line.trim.isEmpty || line.startsWith "*" then continue
    if line.contains '\t' then throw "expected space-separated MPS"
    let tokens := words line
    if !line.startsWith " " then
      match stage,tokens with
      | "start", ["NAME",_] => stage := "name"
      | "name", ["ROWS"] => stage := "rows"
      | "rows", ["COLUMNS"] => stage := "cols"
      | "cols", ["RHS"] =>
        if marked then throw "unclosed integer marker"
        stage := "rhs"
      | "rhs", ["BOUNDS"] =>
        group := ""
        stage := "bounds"
      | "bounds", ["ENDATA"] => stage := "end"
      | _,_ => throw s!"unexpected section in {stage}"
      continue
    match stage with
    | "rows" =>
      let [k,r] := tokens | throw "row declaration"
      if rows.contains r || !["E","G","L","N"].contains k then throw "invalid row"
      if k == "N" then
        if obj != "" then throw "multiple objectives"
        obj := r
      rows := rows.insert r k
      if rounding.isSome && k != "N" then base := base.push r
    | "cols" =>
      let name :: entries := tokens | throw "column"
      if let ["'MARKER'",tag] := entries then
        if tag != (if marked then "'INTEND'" else "'INTORG'") then throw "integer marker"
        marked := !marked
        previous := ""
        continue
      if name != previous then
        if columns.contains name then throw "noncontiguous column"
        columns := columns.insert name marked
        if rounding.isSome then cols := cols.push name
        previous := name
        seen := {}
      let value := x.getD name 0
      if marked && !value.isInt then throw s!"nonintegral {name} = {value}"
      for (r,a) in ← pairs entries do
        if !rows.contains r || seen.contains r then throw "unknown or duplicate coefficient"
        if dual.isSome then
          if let some js := sources[r]? then
            if a != 1 then throw "expected unit packing coefficient"
            sources := sources.insert r (name :: js)
          if let some w := weights[r]? then sums := sums.insert name (sums.getD name 0 + w*a)
        if network && r != obj then incidence := incidence.insert name ((r,a) :: incidence.getD name [])
        if (projection.isSome || rounding.isSome) && r != obj then
          incidence := incidence.insert r ((name,a) :: incidence.getD r [])
        seen := seen.insert r
        lhs := lhs.insert r (lhs.getD r 0 + a * value)
        if r == obj then prices := prices.insert name a
        else if a != 0 then nnz := nnz + 1
    | "rhs" =>
      let key :: entries := tokens | throw "rhs"
      if group != "" && group != key then throw "multiple RHS"
      group := key
      for (r,a) in ← pairs entries do
        if !rows.contains r || rhs.contains r || r == obj then throw "unsupported RHS"
        rhs := rhs.insert r a
    | "bounds" =>
      let [kind,key,c,v] := tokens | throw "bound"
      if group != "" && group != key then throw "multiple bound groups"
      group := key
      if !columns.contains c then throw "unknown bound column"
      let val ← number v
      if kind == "UP" && !upper.contains c then upper := upper.insert c val
      else if kind == "LO" && !lower.contains c then lower := lower.insert c val
      else if kind == "FX" && !lower.contains c && !upper.contains c then
        lower := lower.insert c val
        upper := upper.insert c val
      else throw "unsupported or duplicate bound"
    | _ => throw "record outside section"
  if stage != "end" || obj == "" || columns.isEmpty then throw "incomplete MPS"
  for (c,_) in x do
    if !columns.contains c then throw s!"unknown coordinate {c}"
  for (c,integer) in columns do
    let value := x.getD c 0
    if integer && !upper.contains c then throw s!"missing integer upper bound {c}"
    if value < lower.getD c 0 then throw s!"lower bound {c}"
    if let some bound := upper[c]? then
      if bound < value then throw s!"upper bound {c}"
  let constraints := rows.toList.filter fun p => p.1 != obj
  if !checkRows constraints lhs rhs then
    for (r,k) in constraints do
      if !satisfies k (lhs.getD r 0) (rhs.getD r 0) then throw s!"row {r}"
    throw "row check failed"
  let cost := lhs.getD obj 0
  if cost != claimed then throw s!"objective {cost} != {claimed}"
  let mut extra := ""
  if let some (scale,k) := opening then
    if scale == 0 then throw "zero price scale"
    let mut slack := 0
    let mut count := 0
    let mut opened := 0
    for (c,integer) in columns do
      let price := prices.getD c 0 * mkRat (Int.ofNat scale) 1
      if integer then
        if lower.getD c 0 != 0 || upper[c]? != some 1 then throw s!"not binary {c}"
        if !price.isInt || price < 0 then throw s!"unsupported price {c}"
        count := count + 1
        if x.getD c 0 == 1 then opened := opened + 1
        slack := slack + (k - price.num.toNat)
      else if price != 0 then throw s!"nonzero continuous cost {c}"
    extra := s!" binary={count} opened={opened} scale={scale} threshold={k} deficit={slack}"
    if network then
      if lower.toList.any (fun p => p.2 != 0) then throw "nonzero network lower bound"
      let net ← decodeNetwork rows rhs columns upper incidence prices scale
      let costs ← priceTrees net
      extra := extra ++ s!" nodes={net.n} treeCosts={costs}"
  if let some witness := projection then
    if network || opening.isSome then throw "incompatible modes"
    for (key,isInt) in columns do
      if !isInt || lower.getD key 0 != 0 || upper[key]? != some 1 then throw "expected binary MPS"
    let statement ← projectFour witness rows rhs prices incidence
    extra := "\n" ++ statement
  if dual.isSome then
    if projection.isSome || network || opening.isSome then throw "incompatible modes"
    let (combined,offset) ← applyTriangles cuts rows rhs lower sources sums
    extra ← dualBound factor offset weights combined rows rhs prices lower upper columns
    if !cuts.isEmpty then extra := extra ++ s!" triangles={cuts.size}"
  if let some file := rounding then
    if projection.isSome || network || opening.isSome || dual.isSome then throw "incompatible modes"
    extra ← roundingBound file base cols rows rhs prices lower upper columns incidence
  return s!"point_checked rows={rows.size-1} columns={columns.size} nonzeros={nnz} objective={cost} optimality=open{extra}"

end ORProof.SparsePoint

def main (args : List String) : IO UInt32 := do
  let model::sol::options := args | throw (IO.userError "expected MPS and SOL paths")
  let projection ← match options with
    | ["four",file] => some <$> IO.FS.readFile file
    | _ => pure none
  let dual ← match options with
    | ["dual",file] => some <$> IO.FS.readFile file
    | _ => pure none
  let rounding ← match options with
    | ["rounding",file] => some <$> IO.FS.readFile file
    | _ => pure none
  let opening ← match options with
    | ["rounding",_] => pure none
    | ["dual",_] => pure none
    | ["four",_] => pure none
    | [] => pure none
    | [op,s,k] => do
      if op != "opening" && op != "network" then throw (IO.userError "expected opening or network")
      let some scale := s.toNat? | throw (IO.userError "invalid scale")
      let some threshold := k.toNat? | throw (IO.userError "invalid threshold")
      pure (some (scale,threshold))
    | _ => throw (IO.userError "expected (opening|network) scale threshold")
  match ORProof.SparsePoint.replay (← IO.FS.readFile model) (← IO.FS.readFile sol) opening (options.head? == some "network") projection dual rounding with
  | .ok result => IO.println result; return 0
  | .error msg => IO.eprintln msg; return 1
