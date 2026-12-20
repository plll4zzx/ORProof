import ORProof.Structured

namespace ORProof.Structured

/-- Heads reached after initialization and zero or more guarded iterations.
    We intentionally admit even iterations that ignore rank or budget checks.
    An invariant here also covers every successful visit of the checked loop. -/
inductive Head {S : Type} (init test : S → Prop) (body : Code S) : S → Prop where
  | start {s} : init s → Head init test body s
  | back {s t} : Head init test body s → test s → body s = some t → Head init test body t

namespace Head
variable {S : Type} {init test ok : S → Prop} {body : Code S} {rank : S → Int} {s t : S}

theorem invariant (inv : S → Prop)
    (startOK : ∀ x, init x → inv x)
    (nextOK : ∀ x, inv x → test x → ∃ y, body x = some y ∧ inv y)
    (head : Head init test body s) : inv s := by
  induction head with
  | start hx => exact startOK _ hx
  | back _ cond step ih =>
    obtain ⟨y, hy, iy⟩ := nextOK _ ih cond
    rw [step] at hy
    exact Option.some.inj hy ▸ iy

theorem exit (head : Head init test body s) (run : loop ok test rank body s = some t) :
    Head init test body t ∧ ¬test t := by
  suffices ∀ fuel x, Head init test body x → visit ok test rank body fuel x = some t →
      Head init test body t ∧ ¬test t from this _ s head run
  intro fuel
  induction fuel with
  | zero => simp [visit]
  | succ k ih =>
    intro x hx h
    simp only [visit] at h
    split at h
    · split at h
      next go =>
        cases action : body x with
        | none => simp [action] at h
        | some y =>
          simp only [action, Option.some_bind] at h
          split at h
          · exact ih _ (.back hx go action) h
          · contradiction
      next stop =>
        have eq := Option.some.inj h
        exact eq ▸ (show Head init test body x ∧ ¬test x from ⟨hx, stop⟩)
    · contradiction

end Head
end ORProof.Structured
