import ORProof.StackMachine

namespace ORProof.StackMachine

/-- Replacing a vector of the same length writes every component exactly once.
    This counts logical writes, not the cost of the underlying list operations. -/
theorem commitVector (env : Store) (i : Nat) (xs ys : Cell) (w : Work)
    (bound : i < env.length) (old : env[i]? = some (some xs))
    (same : xs.length = ys.length) :
    commit env (i,none,.vector ys) w =
      some (env.set i (some ys),{w with counts := {w.counts with writes := w.counts.writes + ys.length}}) := by
  simp [commit,requireSome,put,old,same,bound,modifyCounts,
        bind,StateT.bind,pure,StateT.pure,guard,modify,modifyGet,StateT.modifyGet]
  rfl

theorem commitOther (env : Store) (i j : Nat) (ys : Cell) (different : i ≠ j) :
    (env.set i (some ys))[j]? = env[j]? := by
  simp [List.getElem?_set,different,Ne.symm different]

end ORProof.StackMachine
