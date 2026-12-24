open ORProof Semantics Transform Subproblem Residual

def stages : Continuation (normalized target) (interval 3 31) Int where
  child := fun s => residual s.point 9 31
  reduce := by
    intro s
    have fixed := unique 3 31 (by decide) s
    refine ⟨fun y => [s.point,y], id, fun _ _ h => h, ?_, ?_⟩
    · intro p hp
      obtain ⟨_,insideBox,rows⟩ := hp
      match p with
      | [] => contradiction
      | [_] => simp [target, inside] at insideBox
      | _ :: _ :: _ :: _ => simp [target, inside] at insideBox
      | [x,y] =>
        simp [target, inside] at insideBox
        simp [target, safe, accepts, dot] at rows
        refine ⟨9-s.point, ?_, trivial, ?_⟩
        · simp [residual, meets, fixed]
        · simp [normalized, target, cost, dot, residual]
          omega
    · intro y hy
      change 0 ≤ y ∧ y ≤ 31 ∧ 9 ≤ s.point + y at hy
      refine ⟨⟨show valid target = true by decide +kernel, ?_, ?_⟩, trivial, ?_⟩
      · simp [inside, target, fixed, hy]
      · simp [safe, accepts, target, dot, hy]
      · simp [normalized, target, cost, dot, residual]

def seed : Solution (interval 3 31) := least 3 31 (by decide)
def solution : Solution (normalized target) :=
  stages.finish seed (fill seed.point 9 31 (by decide) (by decide))
