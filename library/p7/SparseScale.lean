import Std
import ORProof.Audit

/- Homogeneous sparse forms. For rational points, coordinate zero holds the
   positive common denominator. A constant is a term at that coordinate. -/
namespace ORProof.SparseScale

abbrev Row := List (Nat × Int × Int × Int)
abbrev Point := Nat → Int

def checks (s : Int) (r : Row) : Bool :=
  decide (0 < s) && r.all (fun (_, n, d, a) => decide (0 < d ∧ s * n = d * a))

def denom : Row → Int
  | [] => 1
  | (_, _, d, _) :: t => d * denom t

def numerator (x : Point) : Row → Int
  | [] => 0
  | (j, n, d, _) :: t => n * x j * denom t + d * numerator x t

def cleared (x : Point) : Row → Int
  | [] => 0
  | (j, _, _, a) :: t => a * x j + cleared x t

theorem exactValue {s : Int} {r : Row} (ok : checks s r = true) (x : Point) :
    0 < denom r ∧ s * numerator x r = denom r * cleared x r := by
  induction r with
  | nil => simp [denom, numerator, cleared]
  | cons head t ih =>
    obtain ⟨j, n, d, a⟩ := head
    simp only [checks, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hs, ⟨hd, he⟩, ht⟩ := ok
    obtain ⟨pos, eq⟩ := ih (by simp only [checks, Bool.and_eq_true, decide_eq_true_eq, hs, ht, and_self])
    refine ⟨Int.mul_pos hd pos, ?_⟩
    simp only [numerator, denom, cleared, Int.mul_add]
    rw [← Int.mul_assoc s, ← Int.mul_assoc s, he, Int.mul_left_comm s d, eq]
    congr 1 <;> ac_rfl

private theorem cancel {a b c : Int} (hc : 0 < c) : c * a ≤ c * b ↔ a ≤ b :=
  ⟨fun h => Int.le_of_mul_le_mul_left h hc,
    fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hc)⟩

/-- Compare objectives on the same homogeneous scale, or compare a residual
    against the zero vector. Exchanging x and y reverses the inequality. -/
theorem order {s : Int} {r : Row} (ok : checks s r = true) (x y : Point) :
    numerator x r ≤ numerator y r ↔ cleared x r ≤ cleared y r := by
  have hs : 0 < s := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨hd, hx⟩ := exactValue ok x
  rw [← cancel hs, hx, (exactValue ok y).2, cancel hd]

theorem equal {s : Int} {r : Row} (ok : checks s r = true) (x y : Point) :
    numerator x r = numerator y r ↔ cleared x r = cleared y r := by
  have h := order ok x y
  have k := order ok y x
  omega

/-- For a residual sum aᵢxᵢ - b, x 0 is the common denominator of
    the coordinates. This preserves either row sense, including equality. -/
theorem residual {s : Int} {r : Row} (ok : checks s r = true) (x : Point) :
    (numerator x r ≤ 0 ↔ cleared x r ≤ 0) ∧
    (0 ≤ numerator x r ↔ 0 ≤ cleared x r) ∧
    (numerator x r = 0 ↔ cleared x r = 0) := by
  have zero : numerator (fun _ => 0) r = 0 ∧ cleared (fun _ => 0) r = 0 := by
    clear ok
    induction r with
    | nil => simp [numerator, cleared]
    | cons h t ih =>
      obtain ⟨j, n, d, a⟩ := h
      simp [numerator, cleared, ih]
  simpa only [zero.1, zero.2] using
    And.intro (order ok x (fun _ => 0))
      (And.intro (order ok (fun _ => 0) x) (equal ok x (fun _ => 0)))

theorem integral (xs : List (Nat × Int)) :
    checks 1 (xs.map fun (j, a) => (j, a, 1, a)) = true := by
  simp [checks, List.all_eq_true]

end ORProof.SparseScale
