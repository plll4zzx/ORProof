import ORProof.Semantics

/- The decoder consumes the allocation document and the host declaration, never
   projected rows. The kernel checks both exact row identity (including redundant
   constraints) and the relation between the two distinct decision domains. -/
namespace ORProof.Delivery
open Lean ORProof.Semantics

structure Order where
  name : String
  demand : Int
  deadline : Nat
  locked : List Int
  deriving ToExpr

structure CaseData where
  name : String
  capacity : List Nat
  deriving FromJson, ToExpr

structure Source where
  orders : List Order
  shifts : List Nat
  scenarios : List CaseData
  deriving ToExpr

private def checkField (obj : Json) (key value : String) : Except String Unit := do
  unless (← obj.getObjValAs? String key) == value do throw s!"unexpected {key}"

private def decode (raw manifest : Json) : Except String Source := do
  checkField raw "schema" "orproof.allocation.v1"
  checkField manifest "schema" "orproof.task.v1"
  let [op] ← manifest.getObjValAs? (List Json) "transforms" | throw "one transform required"
  checkField op "schema" "orproof.allocation.two-periods.v1"
  checkField op "purpose" "common_feasibility"
  checkField op "revision" (← raw.getObjValAs? String "revision")
  checkField (← raw.getObjVal? "provenance") "kind" "synthetic"
  let base ← (← raw.getObjVal? "scenarios").getObjVal? (← op.getObjValAs? String "base")
  checkField base "authorization" "synthetic"
  let roles ← raw.getObjVal? "roles"
  let rules ← raw.getObjVal? "rules"
  let refs ← op.getObjVal? "rules"
  let mut used : List String := []
  for role in ["delivery","capacity","deadline","lock","procurement","objective"] do
    let key ← roles.getObjValAs? String role
    if key ∈ used then throw "repeated rule"
    used := key :: used
    let rule ← rules.getObjVal? key
    let ref ← refs.getObjVal? role
    checkField ref "key" key
    checkField ref "revision" (← rule.getObjValAs? String "revision")
    checkField rule "approval" "synthetic"
    checkField rule "hardness" (if role == "objective" then "objective" else "hard")
  let units ← raw.getObjVal? "units"
  for field in ["demand","capacity","baseline","locked","purchase_limits"] do
    checkField units field "piece"
  checkField units "shifts" "shift"
  checkField units "deadlines" "shift"
  checkField units "price" "CNY/piece"
  let labels ← manifest.getObjVal? "units"
  checkField labels "objective" "piece"
  let names ← raw.getObjValAs? (List String) "orders"
  let buckets ← raw.getObjValAs? (List String) "buckets"
  let demand ← raw.getObjValAs? (List Nat) "demand"
  let shifts ← raw.getObjValAs? (List Nat) "shifts"
  let deadlines ← raw.getObjValAs? (List Nat) "deadlines"
  let locked ← raw.getObjValAs? (List (List Nat)) "locked"
  let limits ← raw.getObjValAs? (List Nat) "purchase_limits"
  let cases ← op.getObjValAs? (List CaseData) "scenarios"
  unless names.length == demand.length && names.length == deadlines.length &&
      locked.length == names.length && shifts.length == buckets.length &&
      shifts.length == limits.length && limits.take 2 == [0,0] &&
      (limits.drop 2).all (· > 0) && shifts[0]! < shifts[1]! do throw "invalid axes"
  unless !cases.isEmpty && cases.all (fun c => c.capacity.length == 2) do throw "invalid cases"
  let mut orders := #[]
  for name in names, q in demand, d in deadlines, row in locked do
    checkField (← labels.getObjVal? "decisions") name "piece"
    unless row.length == shifts.length && (row.drop 2).all (· == 0) do throw "invalid lock"
    orders := orders.push (Order.mk name q d (row.map Int.ofNat))
  return ⟨orders.toList, shifts, cases⟩

elab "readDelivery " raw:str manifest:str : term => do
  let result := do
    let r ← Json.parse raw.getString
    let m ← Json.parse manifest.getString
    decode r m
  match result with
  | .ok s => return toExpr s
  | .error msg => throwError "invalid allocation: {msg}"

def variableOf (o : Order) : Variable := ⟨o.name, 0, o.demand⟩

private def rows (s : Source) (c : CaseData) : List Row := Id.run do
  let n := s.orders.length
  let total := (s.orders.map Order.demand).sum
  let ones := List.replicate n (1 : Int)
  let mut due := #[]
  let mut locks := #[]
  for (o, i) in s.orders.zipIdx do
    let coeff := (List.range n).map fun k => if i == k then (1 : Int) else 0
    for j in [0,1] do
      if s.shifts[j]! > o.deadline then
        due := due.push (Row.mk s!"deadline_{i}_{j}" coeff (if j == 0 then "le" else "ge")
          (if j == 0 then 0 else o.demand))
      let q := o.locked[j]!
      if q > 0 then
        locks := locks.push (Row.mk s!"lock_{i}_{j}" coeff (if j == 0 then "ge" else "le")
          (if j == 0 then q else o.demand - q))
  return [⟨"capacity_first", ones, "le", c.capacity[0]!⟩,
          ⟨"capacity_second", ones, "ge", total - (c.capacity[1]! : Int)⟩] ++ due.toList ++ locks.toList

def reconstruct (s : Source) : Task :=
  ⟨"orproof.fixed.v1", "piece", "fixed_all", "complete", "optimal", s.orders.map variableOf,
   s.scenarios.map (fun c => ⟨c.name, rows s c⟩), "minimize", List.replicate s.orders.length 0, 0⟩

abbrev Schedule := List (List Int)

/-- Full delivery in two regular periods, no purchases in any other bucket. -/
def delivered (extra : Nat) : List Order → Schedule → Prop
  | [], [] => True
  | o :: os, (x :: y :: tail) :: rest =>
    0 ≤ x ∧ 0 ≤ y ∧ x + y = o.demand ∧ tail = List.replicate extra 0 ∧ delivered extra os rest
  | _, _ => False

def recover (extra : Nat) : List Order → Point → Schedule
  | o :: os, x :: xs => (x :: (o.demand - x) :: List.replicate extra 0) :: recover extra os xs
  | _, _ => []

def first (a : Schedule) : Point := a.map fun row => row.headD 0

theorem project (k : Nat) (os : List Order) (a : Schedule) (h : delivered k os a) :
    inside (os.map variableOf) (first a) ∧ recover k os (first a) = a := by
  induction os generalizing a with
  | nil => cases a <;> simp_all [delivered, first, recover, inside]
  | cons o os ih =>
    match a with
    | [] | [] :: _ | [_] :: _ => simp [delivered] at h
    | (x :: y :: tail) :: rest =>
      obtain ⟨hx,hy,eq,rfl,hr⟩ := h
      obtain ⟨dom,back⟩ := ih rest hr
      change inside (variableOf o :: _) (x :: first rest) ∧
        (x :: (o.demand - x) :: _) :: recover k os (first rest) = _
      rw [back, show o.demand - x = y by omega]
      exact ⟨⟨hx, show x ≤ o.demand by omega, dom⟩, rfl⟩

theorem restore (k : Nat) (os : List Order) (p : Point) (h : inside (os.map variableOf) p) :
    delivered k os (recover k os p) ∧ first (recover k os p) = p := by
  induction os generalizing p with
  | nil => cases p <;> simp_all [inside, delivered, first, recover]
  | cons o os ih =>
    cases p with
    | nil => simp [inside] at h
    | cons x xs =>
      change 0 ≤ x ∧ x ≤ o.demand ∧ inside (os.map variableOf) xs at h
      obtain ⟨rest,back⟩ := ih xs h.2.2
      exact ⟨⟨h.1, by omega, by omega, rfl, rest⟩, congrArg (x :: ·) back⟩


/-- Check the original inequalities directly on quantities, including all locked
    buckets. No affine coefficients, reduced rows or objective enter this test. -/
def allowed (s : Source) (a : Schedule) (c : CaseData) : Bool :=
  let loads := fun j : Nat => (a.map fun row => row[j]!).sum
  decide (loads 0 ≤ (c.capacity[0]! : Int)) && decide (loads 1 ≤ (c.capacity[1]! : Int)) &&
  (s.orders.zip a).all fun (o,row) =>
    ((row.zip s.shifts).zip o.locked).all fun ((amount,shift),locked) =>
      decide (locked ≤ amount) && (amount == 0 || decide (shift ≤ o.deadline))

def expand (s : Source) := recover (s.shifts.length - 2) s.orders

def Common (s : Source) (a : Schedule) : Prop :=
  delivered (s.shifts.length - 2) s.orders a ∧ ∀ c ∈ s.scenarios, allowed s a c = true

def agrees (s : Source) (t : Task) : Bool :=
  (box t.variables).all fun p =>
    decide (s.scenarios.map (allowed s (expand s p)) = t.scenarios.map (fun c => accepts c p))

theorem sameCases (s : Source) (t : Task) (h : agrees s t = true)
    (p : Point) (mem : inside t.variables p) :
    (∀ c ∈ s.scenarios, allowed s (expand s p) c = true) ↔ safe t p = true := by
  have eq := of_decide_eq_true (List.all_eq_true.mp h p ((coverage _ _).mpr mem))
  have all := congrArg (fun xs : List Bool => xs.all id) eq
  simp only [List.all_map, Function.comp_def, id] at all
  rw [← List.all_eq_true, all]
  rfl

/-- Both directions use the same point for every scenario. The finite check
    compares individual scenario verdicts, not just their conjunction. -/
theorem exactProjection (s : Source) (t : Task) (link : reconstruct s = t)
    (ok : agrees s t = true) (a : Schedule) :
    Common s a ↔ ∃ p, (problem t).feasible () p ∧ expand s p = a := by
  subst t
  constructor
  · rintro ⟨rowsOk,casesOk⟩
    obtain ⟨mem,back⟩ := project _ _ _ rowsOk
    refine ⟨first a, ⟨mem, (sameCases _ _ ok _ mem).mp ?_⟩, back⟩
    change expand s (first a) = a at back
    rw [back]
    exact casesOk
  · rintro ⟨p,⟨mem,validPoint⟩,rfl⟩
    exact ⟨(restore _ s.orders _ mem).1, (sameCases _ _ ok _ mem).mpr validPoint⟩

theorem impossible (s : Source) (t : Task) (link : reconstruct s = t)
    (ok : agrees s t = true) (h : Impossible t) : ¬ ∃ a, Common s a := by
  rintro ⟨a,ha⟩
  obtain ⟨p,hp,_⟩ := (exactProjection s t link ok a).mp ha
  exact h.2 p hp

theorem returned (s : Source) (t : Task) (link : reconstruct s = t)
    (ok : agrees s t = true) (p : Point) (h : Possible t p) (output : List Int)
    (eq : (expand s p).flatten = output) : ∃ a, Common s a ∧ a.flatten = output :=
  ⟨expand s p, (exactProjection s t link ok _).mpr ⟨p,h.2,rfl⟩, eq⟩

end ORProof.Delivery
