import ORProof.Separation

/- One immutable instance, two independently replaceable premises. -/
namespace ORProof.Gap
open Semantics Separation

def Upper (t : Task) (p : Point) (u : Int) : Prop :=
  Possible t p ∧ cost t p = u

def Lower (t : Task) (l : Int) : Prop :=
  0 ≤ l ∧ Transform.Bound (minimum t) l

/-- A bound on a relaxation needs a map from every original feasible point.
    A restricted search region cannot be substituted here. -/
theorem global (t : Task) (a : Active) (x : Point) (l : Int)
    (dir : t.direction = "minimize") (sub : Admissible t a)
    (claim : Claim (restrict t a) x l) (nn : 0 ≤ l) : Lower t l := by
  refine ⟨nn, ?_⟩
  intro y hy
  have h := retained t a sub.2.2 x l claim y hy
  simpa [better, dir, minimum] using h

def Ratio (t : Task) (p : Point) (num den : Int) : Prop :=
  t.direction = "minimize" ∧ 0 < den ∧ den ≤ num ∧ Possible t p ∧
    ∀ y, (problem t).feasible () y →
      0 ≤ cost t y ∧ den * cost t p ≤ num * cost t y

theorem close (t : Task) (p : Point) (u l num den : Int)
    (dir : t.direction = "minimize") (pos : 0 < den) (factor : den ≤ num)
    (hi : Upper t p u) (lo : Lower t l) (met : den * u ≤ num * l) :
    Ratio t p num den := by
  refine ⟨dir, pos, factor, hi.1, ?_⟩
  intro y hy
  have h : l ≤ cost t y := lo.2 y hy
  rw [hi.2]
  exact ⟨Int.le_trans lo.1 h,
    Int.le_trans met (Int.mul_le_mul_of_nonneg_left h (by omega))⟩

/-- Exact integer thresholds, conditional on retaining one premise.
    These equivalences do not constrain simultaneous changes. -/
def Targets (u l num den cap floor : Int) : Prop :=
  (∀ v : Int, den * v ≤ num * l ↔ v ≤ cap) ∧
  (∀ b : Int, den * u ≤ num * b ↔ floor ≤ b)

theorem targets (u l num den cap floor : Int)
    (pos : 0 < den) (factor : den ≤ num)
    (left : den * cap ≤ num * l) (next : num * l < den * (cap+1))
    (right : den * u ≤ num * floor) (prev : num * (floor-1) < den * u) :
    Targets u l num den cap floor := by
  have hp : 0 ≤ num := by omega
  constructor
  · intro v
    constructor
    · intro ok
      by_cases gt : v ≤ cap
      · exact gt
      have h := Int.mul_le_mul_of_nonneg_left (show cap+1 ≤ v by omega) (Int.le_of_lt pos)
      omega
    · exact fun h => Int.le_trans (Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pos)) left
  · intro b
    constructor
    · intro ok
      by_cases lt : floor ≤ b
      · exact lt
      have h := Int.mul_le_mul_of_nonneg_left (show b ≤ floor-1 by omega) hp
      omega
    · exact fun h => Int.le_trans right (Int.mul_le_mul_of_nonneg_left h hp)

def hit (t : Task) (cap : Int) (p : Point) : Bool :=
  decide (p ∈ box t.variables) && safe t p && decide (cost t p ≤ cap)

def Meets (t : Task) (cap : Int) (p : Point) : Prop :=
  (problem t).feasible () p ∧ cost t p ≤ cap

theorem hit_iff (t : Task) (cap : Int) (p : Point) :
    hit t cap p = true ↔ Meets t cap p := by
  simp [hit, Meets, problem, coverage]

/-- Scan in ascending index order. The last success wins. -/
def scan (t : Task) (cap : Int) (seed : Point) : List Point → Point
  | [] => seed
  | p :: ps => scan t cap (if hit t cap p then p else seed) ps

def ScanSpec (t : Task) (cap : Int) (seed : Point) (ps : List Point) (answer : Point) : Prop :=
  (answer ∈ ps ∧ Meets t cap answer) ∨
  (answer = seed ∧ ∀ x ∈ ps, ¬ Meets t cap x)

theorem scan_spec (t : Task) (cap : Int) (seed : Point) (ps : List Point) :
    ScanSpec t cap seed ps (scan t cap seed ps) := by
  induction ps generalizing seed with
  | nil => exact .inr ⟨rfl, by simp⟩
  | cons p ps ih =>
    rw [scan]
    rcases ih (if hit t cap p then p else seed) with ⟨mem, ok⟩ | ⟨eq, none⟩
    · exact .inl ⟨List.mem_cons_of_mem _ mem, ok⟩
    · rw [eq]
      split
      · rename_i h
        exact .inl ⟨List.mem_cons_self, (hit_iff _ _ _).mp h⟩
      · rename_i h
        refine .inr ⟨rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact fun ok => h ((hit_iff _ _ _).mpr ok)
        · exact none x tail

theorem scan_ratio (t : Task) (cap : Int) (seed : Point) (ps : List Point)
    (l num den : Int) (validHost : valid t = true) (dir : t.direction = "minimize")
    (pos : 0 < den) (factor : den ≤ num) (bound : Lower t l)
    (limit : den * cap ≤ num * l) (existsHit : ∃ p ∈ ps, Meets t cap p) :
    Ratio t (scan t cap seed ps) num den := by
  rcases scan_spec t cap seed ps with ⟨_, hx, le⟩ | ⟨_, none⟩
  · exact close _ _ _ _ _ _ dir pos factor ⟨⟨validHost,hx⟩,rfl⟩ bound
      (Int.le_trans (Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt pos)) limit)
  · obtain ⟨p,mem,ok⟩ := existsHit
    exact False.elim (none p mem ok)

/-- A positive gap only defeats this pair of premises. -/
theorem insufficient (u l num den : Int) (h : num * l < den * u) :
    ¬ den * u ≤ num * l := Int.not_le.mpr h

end ORProof.Gap
