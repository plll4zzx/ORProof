import ORProof.PrefixComparison

namespace ORProof.LocalRange
open VectorFold

def maximum (n : Int) (f : Nat → Int) (empty : Int) :=
  VectorFold.maximum n.toNat f empty

theorem upper (n : Int) (f : Nat → Int) (d b : Int) :
    maximum n f d ≤ b ↔ (n ≤ 0 → d ≤ b) ∧ ∀ i : Nat, (i : Int) < n → f i ≤ b := by
  constructor
  · intro h
    constructor
    · intro hz
      simpa [maximum, show n.toNat = 0 by omega, VectorFold.maximum] using h
    · exact fun i hi => atMost (n := n.toNat) (by omega) h
  · rintro ⟨hz,h⟩
    unfold maximum
    cases he : n.toNat with
    | zero => exact hz (by omega)
    | succ k =>
      change peak f k ≤ b
      have bound : ∀ j, j ≤ k → f j ≤ b := fun j _ => h j (by omega)
      clear he
      induction k with
      | zero => exact bound 0 (by omega)
      | succ k ih =>
        rw [peak, Int.max_le]
        exact ⟨ih (fun j hj => bound j (by omega)), bound _ (by omega)⟩

theorem atIndex {n : Int} {f : Nat → Int} {d b : Int}
    (h : maximum n f d ≤ b) (i : Nat) (hi : (i : Int) < n) : f i ≤ b :=
  ((upper ..).mp h).2 i hi

theorem witness {n : Int} {f : Nat → Int} {d b : Int}
    (positive : b < maximum n f d) (empty : d ≤ b) :
    ∃ i : Nat, (i : Int) < n ∧ b < f i := by
  apply Classical.byContradiction
  intro missing
  apply Int.not_le_of_gt positive
  apply (upper ..).mpr
  refine ⟨fun _ => empty, ?_⟩
  intro i hi
  exact Int.le_of_not_gt (fun gt => missing ⟨i,hi,gt⟩)

/-- Minimal score among legal actions. On ties take the smallest index. -/
def First (n : Int) (guard : Nat → Prop) (score : Nat → Int) (i : Nat) : Prop :=
  (i : Int) < n ∧ guard i ∧ ∀ j : Nat, (j : Int) < n → guard j →
    score i < score j ∨ (score i = score j ∧ i ≤ j)

theorem unique {n : Int} {g : Nat → Prop} {s : Nat → Int} {i j : Nat}
    (left : First n g s i) (right : First n g s j) : i = j := by
  have a := left.2.2 j right.1 right.2.1
  have b := right.2.2 i left.1 left.2.1
  omega

private theorem finiteFirst (g : Nat → Prop) (s : Nat → Int) (n : Nat) :
    (∃ i : Nat, i < n ∧ g i) → ∃ i, First n g s i := by
  induction n with
  | zero => rintro ⟨i,h,_⟩; omega
  | succ n ih =>
    intro any
    by_cases before : ∃ i : Nat, i < n ∧ g i
    · obtain ⟨i,hi,gi,best⟩ := ih before
      by_cases better : g n ∧ s n < s i
      · refine ⟨n,by omega,better.1,?_⟩
        intro j hj gj
        by_cases e : j = n
        · subst j; omega
        · have := best j (by omega) gj
          omega
      · refine ⟨i,by omega,gi,?_⟩
        intro j hj gj
        by_cases e : j = n
        · subst j
          have : ¬ s n < s i := fun h => better ⟨gj,h⟩
          omega
        · exact best j (by omega) gj
    · obtain ⟨i,hi,gi⟩ := any
      refine ⟨i,by omega,gi,?_⟩
      intro j hj gj
      have a : ¬ i < n := fun h => before ⟨i,h,gi⟩
      have b : ¬ j < n := fun h => before ⟨j,h,gj⟩
      have : i = j := by omega
      subst j; omega

theorem select (n : Int) (g : Nat → Prop) (s : Nat → Int) :
    (∃ i : Nat, (i : Int) < n ∧ g i) → ∃ i, First n g s i := by
  rintro ⟨i,h,gi⟩
  obtain ⟨j,ok⟩ := finiteFirst g s n.toNat ⟨i,by omega,gi⟩
  rw [Int.toNat_of_nonneg (show 0 ≤ n by omega)] at ok
  exact ⟨j,ok⟩

private theorem sumLast (xs : List Int) (v : Int) : (xs ++ [v]).sum = xs.sum + v := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Int.add_assoc]

theorem sumWrite (n : Nat) (p v : Int) (f : Nat → Int)
    (lo : 0 ≤ p) (hi : p < n) :
    ((List.range n).map (fun i : Nat => if (i : Int) = p then v else f i)).sum =
      ((List.range n).map f).sum + v - f p.toNat := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, sumLast]
    by_cases atEnd : (n : Int) = p
    · have eq : (List.range n).map (fun i : Nat => if (i : Int) = p then v else f i) =
          (List.range n).map f := by
        apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        exact if_neg (by omega)
      rw [eq, if_pos atEnd, show p.toNat = n by omega]
      omega
    · rw [if_neg atEnd, ih (by omega)]
      omega

theorem sumZero (n : Nat) : ((List.range n).map (fun _ => (0 : Int))).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, sumLast, ih]

theorem sumBound (n : Int) (f : Nat → Int) (nonneg : 0 ≤ n)
    (each : ∀ i : Nat, (i : Int) < n → f i ≤ 1) :
    ((List.range n.toNat).map f).sum ≤ n := by
  suffices ∀ m : Nat, (m : Int) ≤ n → ((List.range m).map f).sum ≤ (m : Int) by
    simpa [Int.toNat_of_nonneg nonneg] using this n.toNat (by omega)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hi
    have := ih (by omega)
    have := each m (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, sumLast]
    omega

end ORProof.LocalRange
