import ORProof.Audit
import Lean

/- Shared-capacity recourse. Opening and shipment decisions are arbitrary
   functions on the original labels, independent of any candidate or solver. -/
namespace ORProof.Benders
open Lean

abbrev Fn := String → Int
abbrev Matrix := String → Fn
abbrev Opening := String → Bool
abbrev Fixes := List (String × Bool)
abbrev Vec := List (String × Int)

-- Named-coordinate version of the finite-sum laws in library/p7/Ship.lean.
def sum : List String → Fn → Int
  | [], _ => 0
  | i :: is, f => f i + sum is f

theorem add (is : List String) (f g : Fn) :
    sum is (fun i => f i + g i) = sum is f + sum is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sum, ih]; omega

theorem sub (is : List String) (f g : Fn) :
    sum is (fun i => f i - g i) = sum is f - sum is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sum, ih]; omega

theorem mul (is : List String) (f : Fn) (k : Int) :
    sum is (fun i => f i * k) = sum is f * k := by
  induction is with
  | nil => simp [sum]
  | cons i is ih => simp only [sum, ih, Int.add_mul]

theorem swap (is js : List String) (f : Matrix) :
    sum js (fun j => sum is (f j)) = sum is (fun i => sum js (fun j => f j i)) := by
  induction js with
  | nil =>
    induction is with
    | nil => rfl
    | cons i is ih => simp only [sum] at *; omega
  | cons j js ih =>
    simp only [sum, ih, add]

theorem congr (is : List String) (f g : Fn) (h : ∀ i ∈ is, f i = g i) :
    sum is f = sum is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [sum, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem mono (is : List String) (f g : Fn) (h : ∀ i ∈ is, f i ≤ g i) :
    sum is f ≤ sum is g := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih => exact Int.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))


structure Customer where
  name : String
  demand : Int
  costs : Vec
  deriving ToExpr

structure Model where
  scale : Nat
  capacity : Vec
  fixed : Vec
  customers : List Customer
  deriving ToExpr

structure Part where
  name : String
  status : String
  flow : Vec
  deriving FromJson, ToExpr

structure Plan where
  opened : Fixes
  parts : List Part
  deriving FromJson, ToExpr

def get (v : Vec) (s : String) := (v.lookup s).getD 0

def Plan.y (p : Plan) : Opening := fun i => (p.opened.lookup i).getD false

def Plan.x (p : Plan) : Matrix := fun j i =>
  get (((p.parts.map fun part => (part.name, part.flow)).lookup j).getD []) i

structure Cut where
  demandPrice : Vec
  capacityPrice : Vec
  origin : Option Plan
  deriving FromJson, ToExpr

def Cut.u (c : Cut) := get c.demandPrice
def Cut.v (c : Cut) := get c.capacityPrice

def charge (b : Bool) (v : Int) : Int := if b then v else 0

namespace Model

def sites (m : Model) := m.capacity.map Prod.fst
def clients (m : Model) := m.customers.map Customer.name
def demand (m : Model) := get (m.customers.map fun j => (j.name,j.demand))
def cap (m : Model) (y : Opening) := fun i => charge (y i) (get m.capacity i)
def cost (m : Model) : Matrix := fun j i =>
  get (((m.customers.map fun a => (a.name,a.costs)).lookup j).getD []) i

def used (m : Model) (x : Matrix) (i : String) := sum m.clients fun j => x j i

def feasible (m : Model) (y : Opening) (x : Matrix) :=
  (m.clients.all fun j => decide (sum m.sites (x j) = m.demand j) &&
    m.sites.all fun i => decide (0 ≤ x j i)) &&
  m.sites.all fun i => decide (m.used x i ≤ m.cap y i)

def total (m : Model) (y : Opening) (x : Matrix) :=
  (sum m.sites fun i => charge (y i) (get m.fixed i)) +
  sum m.clients fun j => sum m.sites fun i => x j i * m.cost j i

def recovered (m : Model) (p : Plan) :=
  decide (p.opened.map Prod.fst = m.sites ∧ p.parts.map Part.name = m.clients) &&
  (p.parts.all fun a => decide (a.status = "feasible" ∧ a.flow.map Prod.fst = m.sites)) &&
  m.feasible p.y p.x

def dual (m : Model) (c : Cut) :=
  decide (c.demandPrice.map Prod.fst = m.clients ∧ c.capacityPrice.map Prod.fst = m.sites) &&
  (m.sites.all fun i => decide (0 ≤ c.v i)) &&
  m.clients.all fun j => m.sites.all fun i => decide (c.u j ≤ m.cost j i + c.v i)

def base (m : Model) (c : Cut) := sum m.clients fun j => m.demand j * c.u j
def coefficient (m : Model) (c : Cut) (i : String) := get m.fixed i - get m.capacity i * c.v i
def bound (m : Model) (c : Cut) (y : Opening) :=
  m.base c + sum m.sites fun i => charge (y i) (m.coefficient c i)

variable {m : Model} {y : Opening} {x : Matrix} {c : Cut}

theorem capacityCut (ok : m.feasible y x = true) :
    sum m.clients m.demand ≤ sum m.sites (m.cap y) := by
  simp only [feasible, Bool.and_eq_true] at ok
  rw [congr m.clients m.demand (fun j => sum m.sites (x j)) (fun j hj =>
    (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok.1 j hj)).1).symm)]
  rw [swap]
  exact mono _ _ _ (fun i hi => of_decide_eq_true (List.all_eq_true.mp ok.2 i hi))

/-- This inequality applies to every assignment, not only the opening
    used to obtain the multipliers. It includes the original fixed charges. -/
theorem costCut (d : m.dual c = true) (ok : m.feasible y x = true) :
    m.bound c y ≤ m.total y x := by
  simp only [dual, feasible, Bool.and_eq_true] at d ok
  let shipping := fun j i => x j i * m.cost j i
  let rent := fun j i => x j i * c.v i
  have per : ∀ j ∈ m.clients, m.demand j * c.u j ≤
      sum m.sites (shipping j) + sum m.sites (rent j) := by
    intro j hj
    have row := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok.1 j hj)
    rw [← of_decide_eq_true row.1, ← mul, ← add]
    apply mono
    intro i hi
    have nonneg := of_decide_eq_true (List.all_eq_true.mp row.2 i hi)
    have ineq := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp d.2 j hj) i hi)
    simpa only [Int.mul_add,shipping,rent] using Int.mul_le_mul_of_nonneg_left ineq nonneg
  have prices : sum m.clients (fun j => sum m.sites (rent j)) ≤
      sum m.sites (fun i => m.cap y i * c.v i) := by
    rw [swap]
    apply mono
    intro i hi
    unfold rent
    rw [mul]
    exact Int.mul_le_mul_of_nonneg_right
      (of_decide_eq_true (List.all_eq_true.mp ok.2 i hi))
      (of_decide_eq_true (List.all_eq_true.mp d.1.2 i hi))
  have coefficients : (sum m.sites fun i => charge (y i) (m.coefficient c i)) =
      (sum m.sites fun i => charge (y i) (get m.fixed i)) -
      sum m.sites (fun i => m.cap y i * c.v i) := by
    rw [← sub]
    apply congr
    intro i _
    cases e : y i <;> simp [charge,coefficient,cap,e]
  have inequality := mono m.clients _ _ per
  rw [add] at inequality
  unfold bound base total
  rw [coefficients]
  unfold shipping at inequality
  omega

end Model

inductive Cover where
  | shortage
  | price (index : Nat)
  | split (off on : Cover)
  deriving ToExpr

def Agrees (ys : Fixes) (y : Opening) : Prop :=
  ∀ s b, ys.lookup s = some b → y s = b

theorem extend {ys : Fixes} {y : Opening} (h : Agrees ys y) (i : String) :
    Agrees ((i,y i) :: ys) y := by
  intro s b hb
  by_cases eq : s = i
  · subst s; simpa using hb
  · have ne : (s == i) = false := by simp [eq]
    exact h s b (by simpa [List.lookup,ne] using hb)

namespace Model

def room (m : Model) (ys : Fixes) :=
  sum m.sites fun i =>
    match ys.lookup i with
    | some b => charge b (get m.capacity i)
    | none => max 0 (get m.capacity i)

def floor (m : Model) (ys : Fixes) (c : Cut) :=
  m.base c + sum m.sites fun i =>
    match ys.lookup i with
    | some b => charge b (m.coefficient c i)
    | none => min 0 (m.coefficient c i)

def validCut (m : Model) (c : Cut) :=
  m.dual c && match c.origin with
  | none => true
  | some p => m.recovered p && decide (m.bound c p.y = m.total p.y p.x)

theorem recourse {m : Model} {c : Cut} {p : Plan}
    (ok : m.validCut c = true) (atPlan : c.origin = some p) :
    m.feasible p.y p.x = true ∧
    ∀ f, m.feasible p.y f = true → m.total p.y p.x ≤ m.total p.y f := by
  simp only [validCut,atPlan,recovered,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.2.1.2,?_⟩
  intro f h
  rw [← ok.2.2]
  exact costCut ok.1 h

def closed (m : Model) (cs : List Cut) (target : Int) : Fixes → List String → Cover → Bool
  | ys, _, .shortage => decide (m.room ys < sum m.clients m.demand)
  | ys, _, .price k =>
    match cs[k]? with
    | none => false
    | some c => decide (target ≤ m.floor ys c)
  | ys, i :: rest, .split off on =>
    m.closed cs target ((i,false) :: ys) rest off &&
    m.closed cs target ((i,true) :: ys) rest on
  | _, [], .split _ _ => false

variable {m : Model} {y : Opening} {x : Matrix} {c : Cut} {ys : Fixes}

theorem roomBound (h : Agrees ys y) (ok : m.feasible y x = true) :
    sum m.clients m.demand ≤ m.room ys := by
  refine Int.le_trans (capacityCut ok) (mono _ _ _ ?_)
  intro i _
  unfold cap
  cases e : ys.lookup i with
  | some b => simp [h _ _ e]
  | none => cases y i <;> simp [charge] <;> omega

theorem floorBound (h : Agrees ys y) (d : m.dual c = true) (ok : m.feasible y x = true) :
    m.floor ys c ≤ m.total y x := by
  refine Int.le_trans (Int.add_le_add (Int.le_refl _) (mono _ _ _ ?_)) (costCut d ok)
  intro i _
  cases e : ys.lookup i with
  | some b => simp [h _ _ e]
  | none => cases y i <;> simp [charge] <;> omega

theorem globalBound {cs : List Cut} {target : Int} {rest : List String} {tree : Cover}
    (valid : cs.all m.validCut = true)
    (done : m.closed cs target ys rest tree = true)
    (h : Agrees ys y) (ok : m.feasible y x = true) : target ≤ m.total y x := by
  induction tree generalizing ys rest with
  | shortage =>
    have impossible := roomBound h ok
    simp only [closed,decide_eq_true_eq] at done
    omega
  | price k =>
    unfold closed at done
    cases getCut : cs[k]? with
    | none => simp [getCut] at done
    | some cut =>
      have mem := List.mem_of_getElem? getCut
      have dual := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp valid cut mem)
      simp only [getCut,decide_eq_true_eq] at done
      exact Int.le_trans done (floorBound h dual.1 ok)
  | split off on ih₀ ih₁ =>
    cases rest with
    | nil => simp [closed] at done
    | cons i rest =>
      simp only [closed,Bool.and_eq_true] at done
      have step := extend h i
      cases e : y i with
      | false => rw [e] at step; exact ih₀ done.1 step
      | true => rw [e] at step; exact ih₁ done.2 step

def priced (m : Model) (p : Plan) (v : Int × Int) :=
  m.recovered p && decide (0 < m.scale ∧ 0 < v.2 ∧
    v.1 * m.scale = m.total p.y p.x * v.2)

theorem optimum {cs : List Cut} {tree : Cover} {p : Plan} {v : Int × Int}
    (verified : m.priced p v = true)
    (valid : cs.all m.validCut = true)
    (done : m.closed cs (m.total p.y p.x) [] m.sites tree = true) :
    m.feasible p.y p.x = true ∧ 0 < m.scale ∧ 0 < v.2 ∧
    v.1 * m.scale = m.total p.y p.x * v.2 ∧
    ∀ z f, m.feasible z f = true → m.total p.y p.x ≤ m.total z f := by
  simp only [priced,recovered,Bool.and_eq_true,decide_eq_true_eq] at verified
  exact ⟨verified.1.2,verified.2.1,verified.2.2.1,verified.2.2.2,
    fun _ _ h => globalBound valid done (by simp [Agrees]) h⟩

theorem infeasible (h : m.room [] < sum m.clients m.demand) :
    ∀ y x, m.feasible y x ≠ true := by
  intro y x ok
  have enough := roomBound (ys := []) (by simp [Agrees]) ok
  omega

end Model

/- Interpret the original parameter tables in Lean. Both dimensions have
   explicit labels. Demand rows and facility columns cannot be interchanged. -/
private def entries (x : Json) : Except String (List (String × Json)) := do
  return ((← x.getObj?).fold (fun xs k v => (k,v) :: xs) []).reverse

private def amount (x : Json) (scale : Nat) : Except String Int := do
  if let .num _ := x then return (← fromJson? (α := Int) x) * scale
  let [n,d] ← x.getObjValAs? (List Int) "rat" | throw "expected rational"
  if d == 0 then throw "zero denominator"
  let units := n * (scale : Int) / d
  unless units * d == n * scale do throw "inexact unit"
  return units

private def decode (raw : Json) (scale : Nat) : Except String Model := do
  let m ← raw.getObjVal? "model"
  unless (← raw.getObjValAs? String "schema") == "orproof.scope.v1" &&
      (← m.getObjValAs? String "kind") == "decomposition" &&
      (← m.getObjValAs? String "coupling") == "shared_capacity" &&
      (← m.getObjValAs? String "direction") == "minimize" &&
      (← m.getObjValAs? String "bound") == "lower" && scale > 0 do throw "wrong model"
  let master ← entries (← m.getObjVal? "master")
  let capacity : Vec ← master.mapM fun (i,s) => do
    return (i, Int.ofNat (← s.getObjValAs? Nat "capacity"))
  let fixed : Vec ← master.mapM fun (i,s) => do
    return (i, ← amount (← s.getObjVal? "fixed") scale)
  let customers : List Customer ← (← entries (← m.getObjVal? "subproblems")).mapM fun (j,r) => do
    let costs : Vec ← (← entries (← r.getObjVal? "cost")).mapM fun (i,x) => do
      return (i, ← amount x scale)
    unless costs.map Prod.fst == capacity.map Prod.fst do throw "mismatched shipping costs"
    return ⟨j, Int.ofNat (← r.getObjValAs? Nat "demand"), costs⟩
  if customers.isEmpty || master.isEmpty then throw "empty assignment"
  return ⟨scale,capacity,fixed,customers⟩

private def submitted (raw : Json) (scale : Nat) : Except String (Plan × Int) := do
  unless (← raw.getObjValAs? String "claim") == "feasible" do throw "wrong claim"
  let opened : Fixes ← (← entries (← raw.getObjVal? "open")).mapM fun (i,x) => do
    let b ← fromJson? (α := Nat) x
    unless b ≤ 1 do throw "not binary"
    return (i,b == 1)
  let parts : List Part ← (← entries (← raw.getObjVal? "parts")).mapM fun (j,r) => do
    let flow : Vec ← (← entries (← r.getObjVal? "flow")).mapM fun (i,x) => do
      return (i, Int.ofNat (← fromJson? (α := Nat) x))
    return ⟨j, ← r.getObjValAs? String "status",flow⟩
  return (⟨opened,parts⟩, ← amount (← raw.getObjVal? "value") scale)

private partial def tree : Json → Except String Cover
  | .str "capacity" => pure .shortage
  | .arr #[off,on] => do return .split (← tree off) (← tree on)
  | x => do return .price (← fromJson? x)

elab "readAssignment " raw:str scale:num : term => do
  match Json.parse raw.getString >>= (decode · scale.getNat) with
  | .ok m => return toExpr m
  | .error e => throwError e

elab "readFeasible " raw:str scale:num : term => do
  match Json.parse raw.getString >>= (submitted · scale.getNat) with
  | .ok c => return toExpr c
  | .error e => throwError e

elab "readCuts " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := List Cut)) with
  | .ok cs => return toExpr cs
  | .error e => throwError e

elab "readPlan " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Plan)) with
  | .ok p => return toExpr p
  | .error e => throwError e

elab "readCover " raw:str : term => do
  match Json.parse raw.getString >>= tree with
  | .ok t => return toExpr t
  | .error e => throwError e

end ORProof.Benders
