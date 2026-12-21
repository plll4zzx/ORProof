import ORProof.KeyedDomain
import ORProof.Audit
open ORProof.Keyed

@[simp] private theorem numTwo : (2 : Number).num = 2 := rfl
@[simp] private theorem negOneNum : (-1 : Number).num = -1 := rfl
@[simp] private theorem oneNeZero : (1 : Number) ≠ 0 := by decide +kernel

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
  simp [Domain, Readable, vec, eval, List.lookup] <;> decide +kernel
theorem negativeDenied : ¬ Domain [] vec [] (.read "at" "q" (.lit (-1))) := by
  simp [Domain, Readable, eval]
theorem divisorDenied : ¬ Domain [] [] [] broken := by
  simp [broken, Domain, Stops, eval] <;> decide +kernel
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

def fraction : Expr := .lit (Std.Internal.mkRat 5 2)
theorem fractionIndexDenied : ¬ Domain [] table [] (.read "has" "q" fraction) := by
  intro h
  obtain ⟨_, i, hi, ⟨hd,_⟩,_⟩ := h
  simp [fraction,eval] at hi
  subst i
  exact (by decide +kernel : (Std.Internal.mkRat 5 2).den ≠ 1) hd

theorem fractionDivisorDenied : ¬ Domain [] [] [] (.binary "ceil_div" (.lit 1) fraction) := by
  simp [fraction, Domain, Stops, eval]
  decide +kernel

theorem fractionDividendDenied : ¬ Domain [] [] [] (.binary "ceil_div" fraction (.lit 2)) := by
  simp [fraction, Domain, Stops, eval]
  decide +kernel
