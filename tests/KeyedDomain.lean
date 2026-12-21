import ORProof.KeyedDomain
import ORProof.Audit
open ORProof.Keyed
def table : Context := [("q", .table [(4,1)])]
def vec : Context := [("q", .vector [1])]
def absent : Expr := .read "get" "q" (.lit 2)
def broken : Expr := .binary "ceil_div" (.lit 5) (.lit 0)
def existsRead : Expr := .fold "exists" "k" "s" (.read "get" "q" (.ref "k"))
def allRead : Expr := .fold "forall" "k" "s" (.read "get" "q" (.ref "k"))
theorem missingAllowed : Domain [] table [] (.read "has" "q" (.lit 2)) :=
  evalDomain (v := 0) (by decide +kernel)
theorem readDenied : ¬ Domain [] table [] absent := by
  simp [absent, Domain, Readable, table, eval, List.lookup]
theorem slotDenied : ¬ Domain [] vec [] (.read "at" "q" (.lit 1)) := by
  simp [Domain, Readable, vec, eval, List.lookup]
theorem negativeDenied : ¬ Domain [] vec [] (.read "at" "q" (.lit (-1))) := by
  simp [Domain, Readable, eval]
theorem divisorDenied : ¬ Domain [] [] [] broken := by
  simp [broken, Domain, Stops, eval]
theorem guarded : Domain [] [] [] (.binary "or" (.lit 1) broken) :=
  evalDomain (v := 1) (by decide +kernel)
theorem nested : ¬ Domain [] table [] (.read "has" "q" absent) := by
  intro h
  exact readDenied h.1
theorem suffixSkipped : Domain [("s",[4,2])] table [] existsRead :=
  evalDomain (v := 1) (by decide +kernel)
theorem earlierRequired : ¬ Domain [("s",[2,4])] table [] existsRead := by
  intro h
  simp [existsRead, Domain, List.lookup, foldRule, PrefixDomain, Readable, table, eval] at h
theorem laterRequired : ¬ Domain [("s",[4,2])] table [] allRead := by
  intro h
  simp [allRead, Domain, List.lookup, foldRule, PrefixDomain, Readable, table,
    Stops, eval, access, guard] at h
theorem emptyProduct : Domain [("s",[])] table [] (.fold "product_over" "k" "s" absent) :=
  evalDomain (v := 1) (by decide +kernel)
theorem sumStrict : ¬ Domain [("s",[4])] table [] (.fold "sum_over" "k" "s" absent) := by
  simp [Domain, absent, eval, table, List.lookup, foldRule, PrefixDomain, Readable]
theorem zeroProductStrict :
    ¬ Domain [("s",[4,2])] [("q",.table [(4,0)])] []
        (.fold "product_over" "k" "s" (.read "get" "q" (.ref "k"))) := by
  simp [Domain, List.lookup, foldRule, PrefixDomain, Readable, Stops, eval, access, guard]
