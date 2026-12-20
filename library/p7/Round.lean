/- Coordinates x/d need not share the monetary unit used for weights and prices. -/
namespace Half
open Weighted VectorGoal ORProof.Indexed
variable (p : Inputs)

def relaxed (x : QVec) (d : Int) :=
  0 < d ∧ (∀ i, i < p.i1 → 0 ≤ x i ∧ x i ≤ d) ∧
  ∀ e, e < p.i0 → d ≤ x (p.i2 e) + x (p.i3 e)

def cut (x : QVec) (d : Int) : Vec := fun i => if d ≤ 2 * x i then 1 else 0

theorem threshold (t q : Int) (den : 0 < q) :
    (0 < t ∧ 2 * t ≤ q ∧ q ≤ 2 * t) ↔ 2 * t = q := by omega

theorem lift (y : Vec) (hy : feasible p y) :
    relaxed p (fun i => y i) 1 ∧ value p (fun i => y i) = cost p y := by
  refine ⟨⟨by decide, ?_, ?_⟩, rfl⟩
  · intro i hi
    have a := (hy.1 i hi).2
    dsimp; omega
  · intro e he
    have a := hy.2 e he
    dsimp; omega

theorem rounded (h : validInput p) (x : QVec) (d : Int) (hx : relaxed p x d) :
    feasible p (cut x d) ∧ cost p (cut x d) * d ≤ value p x * 2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i _
    unfold cut
    split <;> omega
  · intro e he
    have a := hx.2.2 e he
    unfold cut
    split <;> split <;> omega
  · unfold cost value
    rw [← scaleI, ← scaleI]
    apply monoI
    intro i hi
    rw [Int.mul_assoc, Int.mul_assoc]
    apply Int.mul_le_mul_of_nonneg_left _ (weight p h hi)
    have nonneg := (hx.2.1 i hi).1
    unfold cut
    split <;> simp <;> omega

theorem lpOptimal (h : validInput p) (x z : QVec) (d : Int) (hx : relaxed p x d)
    (hz : dual p z) (eq : value p x = sumI p.i0 z * d)
    (y : QVec) (b : Int) (hy : relaxed p y b) :
    value p x * b ≤ value p y * d := by
  have le := lower p h z y b hz (fun i hi => (hy.2.1 i hi).1) hy.2.2
  rw [eq, Int.mul_assoc, Int.mul_comm d b, ← Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt hx.1)

theorem certified (h : validInput p) (x z : QVec) (d : Int) (hx : relaxed p x d)
    (hz : dual p z) (eq : value p x = sumI p.i0 z * d) : post p (cut x d) := by
  obtain ⟨ok, high⟩ := rounded p h x d hx
  refine ⟨ok, ?_⟩
  intro y hy
  refine ⟨nonneg p h y, ?_⟩
  obtain ⟨lifted,same⟩ := lift p y hy
  have low := lpOptimal p h x z d hx hz eq _ 1 lifted
  rw [same, Int.mul_one] at low
  rw [Int.one_mul]
  apply Int.le_of_mul_le_mul_right _ hx.1
  rw [Int.mul_assoc]
  omega

end Half
