import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace ORProof

/-- Inspect the transitive dependencies of the kernel declarations, including
    their types. Failure is distinct from a failed attempt at proving a goal. -/
def audit (decl : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  unless env.constants.contains decl do
    throwError "missing declaration {decl}"
  let deps ← Lean.collectAxioms decl
  IO.println s!"ORPROOF_AXIOMS {decl} {String.intercalate "," (deps.toList.map toString)}"
  for dep in deps do
    unless [`propext, `Quot.sound, `Classical.choice].contains dep do
      throwError "ORPROOF_FORBIDDEN {dep}"

end ORProof
