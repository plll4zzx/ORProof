/- Certification for bounded binary slices. The selection of free columns
   and the construction of a candidate remain outside this verifier. -/
namespace ORProof.BinarySlice
open ORProof.SparseDual

def cube : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (cube n).map (0 :: ·) ++ (cube n).map (1 :: ·)

def Binary (n : Nat) (x : List Int) := x.length = n ∧ ∀ a ∈ x, a = 0 ∨ a = 1

theorem covers (n : Nat) (x : List Int) : x ∈ cube n ↔ Binary n x := by
  induction n generalizing x with
  | zero => cases x <;> simp [cube,Binary]
  | succ n ih =>
    cases x with
    | nil => simp [cube,Binary]
    | cons a xs =>
      simp [cube,ih,Binary]
      constructor
      · rintro (⟨⟨l,h⟩,e⟩ | ⟨⟨l,h⟩,e⟩)
        · exact ⟨l,.inl e.symm,h⟩
        · exact ⟨l,.inr e.symm,h⟩
      · rintro ⟨l,e|e,h⟩
        · exact .inl ⟨⟨l,h⟩,e.symm⟩
        · exact .inr ⟨⟨l,h⟩,e.symm⟩

theorem count (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube,ih,Nat.pow_succ,Nat.mul_two]

def vec (xs : List Int) : Point
  | 0 => 1
  | j+1 => xs[j]?.getD 0

def fits (rows : List Row) (x : List Int) := rows.all fun r => decide (dot (vec x) r ≤ 0)

def check (n : Nat) (rows : List Row) (cost : Row) (x : List Int) (z : Int) : Bool :=
  (cube n).contains x && fits rows x && decide (dot (vec x) cost = z) &&
    (cube n).all fun y => !fits rows y || decide (z ≤ dot (vec y) cost)

def Best (n : Nat) (rows : List Row) (cost : Row) (x : List Int) (z : Int) : Prop :=
  Binary n x ∧ (∀ r ∈ rows, dot (vec x) r ≤ 0) ∧ dot (vec x) cost = z ∧
  ∀ y, Binary n y → (∀ r ∈ rows, dot (vec y) r ≤ 0) → z ≤ dot (vec y) cost

theorem sound {n : Nat} {rows : List Row} {cost : Row} {x : List Int} {z : Int}
    (ok : check n rows cost x z = true) : Best n rows cost x z := by
  simp only [check,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨mem,feas⟩,eq⟩,all⟩ := ok
  refine ⟨(covers _ _).mp mem,?_,eq,?_⟩
  · simpa [fits] using feas
  · intro y bin valid
    have hy : fits rows y = true := by simpa [fits] using valid
    simpa [hy] using all y ((covers _ _).mpr bin)

-- Replacing equal left sides by the largest constant preserves feasibility
-- if every kept row occurred and every discarded row is dominated.
theorem compress (rows kept : List (Int × Row)) (x : Point)
    (subset : ∀ t ∈ kept, t ∈ rows)
    (dominates : ∀ a r, (a,r) ∈ rows → ∃ b, (b,r) ∈ kept ∧ a ≤ b) :
    (∀ t ∈ rows, t.1 + dot x t.2 ≤ 0) ↔ ∀ t ∈ kept, t.1 + dot x t.2 ≤ 0 := by
  constructor
  · exact fun h t ht => h t (subset t ht)
  · intro h t ht
    rcases t with ⟨a,r⟩
    obtain ⟨b,hb,le⟩ := dominates a r ht
    have bound := h (b,r) hb
    simp only at bound ⊢
    omega

end ORProof.BinarySlice
