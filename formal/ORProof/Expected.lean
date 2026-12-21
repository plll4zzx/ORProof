import Lean

namespace ORProof
open Lean Elab Command

/-- Compare the elaborated types before unfolding. Definitional equality alone
    would identify propositions about distinct input constants by computation. -/
def expectTheorem (actual expected : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo a) := env.find? actual | throwError "missing theorem {actual}"
  let some (.thmInfo b) := env.find? expected | throwError "missing host obligation {expected}"
  unless a.levelParams == b.levelParams && a.type.eqv b.type do
    throwError "ORPROOF_STATEMENT {actual}"

/-- Check concrete inputs as elaborated terms as well as their declared types. -/
def expectData (actual expected : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.defnInfo a) := env.find? actual | throwError "missing definition {actual}"
  let some (.defnInfo b) := env.find? expected | throwError "missing host input {expected}"
  unless a.levelParams == b.levelParams && a.type.eqv b.type && a.value.eqv b.value do
    throwError "ORPROOF_INPUT {actual}"

end ORProof
