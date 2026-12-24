open ORProof Semantics Transform Subproblem Residual

def complement : Reduction (normalized target) (interval 4 12) where
  back := fun d => [12-d]
  transfer := fun d => 3*d - 32
  monotone := by intro a b h; dsimp; omega
  forward := by
    intro p hp
    obtain ⟨_,bounds,rows⟩ := hp
    match p with
    | [] => contradiction
    | _ :: _ :: _ => simp [target, inside] at bounds
    | [x] =>
      simp [target, inside] at bounds
      simp [target, safe, accepts, dot] at rows
      refine ⟨12-x, ?_, trivial, ?_⟩
      · simp [interval]; omega
      · simp [normalized, target, cost, dot, interval]; omega
  reverse := by
    intro d hd
    change 4 ≤ d ∧ d ≤ 12 at hd
    refine ⟨⟨show valid target = true by decide +kernel, ?_, ?_⟩, trivial, ?_⟩
    · simp [target, inside]; omega
    · simp [target, safe, accepts, dot]; omega
    · simp [normalized, target, cost, dot, interval]; omega

def shift : Reduction (interval 4 12) (interval 0 8) where
  back := fun x => x+4
  transfer := fun z => z+4
  monotone := by intro a b h; dsimp; omega
  forward := by
    intro d hd
    change 4 ≤ d ∧ d ≤ 12 at hd
    exact ⟨d-4, ⟨by omega, by omega⟩, trivial, show d-4+4 ≤ d by omega⟩
  reverse := by
    intro x hx
    change 0 ≤ x ∧ x ≤ 8 at hx
    exact ⟨show 4 ≤ x+4 ∧ x+4 ≤ 12 by omega, trivial, Int.le_refl _⟩

def solution : Solution (normalized target) :=
  (complement.compose shift).recover (least 0 8 (by decide))
