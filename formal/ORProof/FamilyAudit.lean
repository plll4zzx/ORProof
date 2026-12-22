import ORProof.Audit

namespace ORProof
open Lean Elab Command

/-- The host elaborates a closed proposition before the proof fragments.
    Compare expressions without reducing definitions, then record exactly
    which audited declarations occur in the kernel dependency closure. -/
def familyAudit (goal proof : Name) (names : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.defnInfo g) := env.checked.get.find? goal | throwError "missing family goal"
  let some (.thmInfo p) := env.checked.get.find? proof | throwError "missing theorem"
  unless g.levelParams == p.levelParams && g.type.isProp && g.value.eqv p.type do
    throwError "ORPROOF_STATEMENT {proof}"
  let (_, s) := ((CollectAxioms.collect proof).run env).run {}
  let deps := names.filter (fun n => n != proof && s.visited.contains n)
  IO.println s!"ORPROOF_CLOSURE {proof} {String.intercalate "," (deps.map toString)}"

end ORProof
