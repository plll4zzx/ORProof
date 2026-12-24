theorem extensionProof : requirement target := by
  intro x y h
  apply Residual.enough
  have rows := h.2.2
  simp [target, ORProof.Semantics.safe, ORProof.Semantics.accepts,
        ORProof.Semantics.dot] at rows
  exact rows
