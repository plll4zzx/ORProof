/-- Task owner supplies the obligation before loading the candidate definitions. -/
def requirement (t : ORProof.Semantics.Task) : Prop :=
  ∀ x y : Int, ORProof.Semantics.Possible t [x,y] → 9 - x ≤ y
