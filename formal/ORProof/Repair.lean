import ORProof.Audit

/- Dual lower bounds for integral network repair. The same box argument with
   zero costs certifies a violated cut. Node prices are not assumptions. -/
namespace ORProof.Repair

structure Arc where
  src : Nat
  dst : Nat
  lo : Int
  hi : Int
  base : Int
  fee : Int

structure Node where
  id : Nat
  supply : Int
  price : Int

def total (c : Arc → Int) : List Arc → List Int → Int
  | e :: es, x :: xs => c e * x + total c es xs
  | _, _ => 0

def bounds : List Arc → List Int → Bool
  | [], [] => true
  | e :: es, x :: xs => decide (e.lo ≤ x ∧ x ≤ e.hi) && bounds es xs
  | _, _ => false

def delta (v : Nat) (e : Arc) : Int :=
  (if e.src == v then 1 else 0) - (if e.dst == v then 1 else 0)

def balanced (ns : List Node) (es : List Arc) (xs : List Int) : Bool :=
  ns.all fun v => total (delta v.id) es xs == v.supply

def feasible (ns : List Node) (es : List Arc) (xs : List Int) : Bool :=
  bounds es xs && balanced ns es xs

def tariff : List Node → Arc → Int
  | [], _ => 0
  | v :: vs, e => v.price * delta v.id e + tariff vs e

def budget : List Node → Int
  | [] => 0
  | v :: vs => v.price * v.supply + budget vs

def floorCost (c : Arc → Int) : List Arc → Int
  | [] => 0
  | e :: es => c e * (if 0 ≤ c e then e.lo else e.hi) + floorCost c es

def dual (c : Arc → Int) (ns : List Node) (es : List Arc) : Int :=
  floorCost (fun e => 1 * c e + tariff ns e) es - budget ns

theorem linear (a : Int) (c d : Arc → Int) (es : List Arc) (xs : List Int) :
    total (fun e => a * c e + d e) es xs = a * total c es xs + total d es xs := by
  induction es generalizing xs with
  | nil => simp [total]
  | cons e es ih =>
    cases xs with
    | nil => simp [total]
    | cons x xs =>
      simp only [total, ih, Int.add_mul, Int.mul_assoc, Int.mul_add]
      omega

theorem priced {ns : List Node} {es : List Arc} {xs : List Int}
    (h : balanced ns es xs = true) : total (tariff ns) es xs = budget ns := by
  induction ns with
  | nil =>
    clear h
    induction es generalizing xs with
    | nil => simp [total, budget]
    | cons e es ih =>
      simp [tariff, budget] at ih
      cases xs <;> simp [total, tariff, ih, budget]
  | cons v vs ih =>
    simp [balanced] at h
    change total (fun e => v.price * delta v.id e + tariff vs e) es xs = _
    rw [linear, h.1, ih (by simpa [balanced] using h.2)]
    rfl

theorem boxLower (c : Arc → Int) {es : List Arc} {xs : List Int}
    (h : bounds es xs = true) : floorCost c es ≤ total c es xs := by
  induction es generalizing xs with
  | nil => simp [total, floorCost]
  | cons e es ih =>
    cases xs with
    | nil => simp [bounds] at h
    | cons x xs =>
      simp [bounds] at h
      apply Int.add_le_add _ (ih h.2)
      split
      · exact Int.mul_le_mul_of_nonneg_left h.1.1 (by assumption)
      · exact Int.mul_le_mul_of_nonpos_left (by omega) h.1.2

theorem weakDual (c : Arc → Int) {ns : List Node} {es : List Arc} {xs : List Int}
    (h : feasible ns es xs = true) : dual c ns es ≤ total c es xs := by
  simp only [feasible, Bool.and_eq_true] at h
  have le := boxLower (fun e => 1 * c e + tariff ns e) h.1
  rw [linear, priced h.2] at le
  unfold dual
  omega

theorem zeroCost (es : List Arc) (xs : List Int) : total (fun _ => 0) es xs = 0 := by
  induction es generalizing xs with
  | nil => rfl
  | cons e es ih => cases xs <;> simp [total, ih]

theorem shortage {ns : List Node} {es : List Arc}
    (h : 0 < dual (fun _ => 0) ns es) : ∀ xs, feasible ns es xs ≠ true := by
  intro xs hx
  have le := weakDual (fun _ => 0) hx
  rw [zeroCost] at le
  omega

/-- A unit of repair cost outweighs the entire attainable range of the original objective. -/
def weight (es : List Arc) : Int :=
  1 - floorCost (fun e => (-1) * e.base + 0) es + (-floorCost Arc.base es)

def combined (es : List Arc) (e : Arc) : Int := weight es * e.fee + e.base

theorem upper {es : List Arc} {xs : List Int} (h : bounds es xs = true) :
    total Arc.base es xs < weight es + floorCost Arc.base es := by
  have le := boxLower (fun e => (-1) * e.base + 0) h
  rw [linear (-1) Arc.base (fun _ => 0), zeroCost] at le
  unfold weight
  omega

def best (ns : List Node) (es : List Arc) (xs : List Int) : Prop :=
  feasible ns es xs = true ∧ ∀ ys, feasible ns es ys = true →
    total Arc.fee es xs < total Arc.fee es ys ∨
      (total Arc.fee es xs = total Arc.fee es ys ∧ total Arc.base es xs ≤ total Arc.base es ys)

theorem minimumRepair {ns : List Node} {es : List Arc} {xs : List Int}
    (h : feasible ns es xs = true)
    (tight : total (combined es) es xs = dual (combined es) ns es) :
    best ns es xs := by
  refine ⟨h, ?_⟩
  intro ys hy
  have le := weakDual (combined es) hy
  rw [← tight] at le
  unfold combined at le
  rw [linear, linear] at le
  simp only [feasible, Bool.and_eq_true] at h hy
  have lo := boxLower Arc.base h.1
  have hi := upper hy.1
  have pos : 0 ≤ weight es := by have := upper h.1; omega
  by_cases eq : total Arc.fee es xs = total Arc.fee es ys
  · rw [eq] at le
    exact .inr ⟨eq, by omega⟩
  left
  by_cases lt : total Arc.fee es xs < total Arc.fee es ys
  · exact lt
  have worse : total Arc.fee es ys + 1 ≤ total Arc.fee es xs := by omega
  have contradiction := Int.mul_le_mul_of_nonneg_left worse pos
  rw [Int.mul_add, Int.mul_one] at contradiction
  omega

end ORProof.Repair
