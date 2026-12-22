"""Compile a joint prefix invariant for any feasible rival, separately from the policy."""
from core.math import canonical, elaborate, fields, identity, require_kind
from core.revision import require
from formal.loops import _and, _require


def quality(guarantee, maximize):
    """Integer cross-products; nonnegativity applies to every feasible rival."""
    lhs, rhs = ("other","own") if maximize else ("own","other")
    if guarantee.kind == "optimal":
        return f"{lhs} ≤ {rhs}"
    n,d = guarantee.amount.numerator,guarantee.amount.denominator
    if guarantee.kind == "additive":
        return f"{d} * {lhs} ≤ {d} * {rhs} + {n}"
    return f"0 ≤ own ∧ 0 ≤ other ∧ {d} * {lhs} ≤ {n} * {rhs}"


class Comparison:
    """Proof hints can strengthen the invariant, never the input assumptions."""
    def __init__(self, g, goal, hint, render):
        _require(goal.kind=="optimal" or goal.kind in ("ratio","additive") and goal.reference=="optimum",
                 "/contract","comparison to every feasible decision",goal.kind)
        self.grade = quality(goal,g.problem.direction=="maximize")
        env = {"own":"own","other":"other","cursor":"(↑i : Int)"}
        env.update({"param_"+d.name:g.params[d.name] for d in g.problem.params if d.kind in ("Int","Nat")})
        facts, linked = [],[]
        self.rows = range(len(g.resources))
        for j,(_,cap,slot) in enumerate(g.resources):
            env.update({f"used{j}":slot,f"spent{j}":f"(v .r{j})",f"limit{j}":cap})
            if g.problem.constraints[j].args[0]==g.problem.objective:
                # Structural equality suggests two invariants. Lean proves both updates.
                facts.extend([f"(own = {slot})", f"(other = v .r{j})"])
                linked.append(j)
        hints = []
        if hint is not None:
            fields(hint,"/comparison",("schema","invariants"))
            require(hint["schema"]=="orproof.prefix-comparison.v1","E_SCHEMA","/comparison",
                    "prefix comparison","unsupported")
            hints = hint["invariants"]
            require(type(hints) is list and len(hints)<=32,"E_BUDGET","/comparison/invariants",
                    "at most 32 invariant clauses","invalid")
        for j,raw in enumerate(hints):
            term = elaborate(raw,{k:"Int" for k in env},f"/comparison/invariants/{j}")
            require_kind(term,("Bool",))
            facts.append(render(term,env))
        self.relation = _and([*facts,"(quality own other)"])
        self.summary = dict(kind=goal.kind,amount=canonical(goal.amount),reference="optimum",
                            equal_columns=linked,clauses=len(hints),hint=identity("prefix-hint",hint),
                            quantifier="every_feasible_vector")

    def emit(self,define,theorem,depend,unpack,hints,compare,split):
        depend("VectorFold","Round.post","Round.lower_iff","Model.step_iff","Model.exit_iff",
               "Model.fits_prefix","Model.comparison")
        define("quality","Int → Int → Prop","fun own other => "+self.grade)
        define("relation","Inputs → Model.Relation Regs Resource",
               "fun p i s v own other => "+self.relation)
        rows = _and([f"q .r{j}" for j in self.rows])
        intro = " ".join(f"h{j}" for j in self.rows)
        # Expand the finite resource quantifier, keeping the decision and length universal.
        cases = ("intro _ r; cases r" if not self.rows else
                 ("intro h r; cases r <;> exact h" if len(self.rows)==1 else
                  f"rintro ⟨{intro.replace(' ', ',')}⟩ r; cases r <;> assumption"))
        forward = "by intro h; exact True.intro" if not self.rows else (
            "by intro h; repeat' first | (apply And.intro) | (apply h)")
        solve = ("    repeat' first | (apply And.intro)"+split+
                 " | (intro) | (solve | simp [Model.add,domain,quality,delta,amount,capacity,relation] at * <;> omega)")
        theorem("comparisonLaws","∀ p, validInput p → (model p).Comparison (relation p) quality",f"""by
  intro p hp
  unfold validInput at hp
  {unpack}
{compare}  have rows (q : Resource → Prop) : (∀ r, q r) ↔ {rows} := by
    constructor
    · exact {forward}
    · {cases}
  constructor
  · simp only [model,relation,quality]
{solve}
  · intro i hi
{hints}
    simp only [model,rows] at hi ⊢
{solve}
  · intro i s hi hs v a b hv old
{hints}
    simp only [model,Round.safe,Model.fits,Model.add,rows,decide_eq_true_eq] at hi hs hv ⊢
{solve}
  · intro s hs v a b hv old
    exact {self._finish()}
""")
        theorem("globalComparison","""∀ p, validInput p →
    ∀ y n, Runs (model p).body (model p).start y n →
    ∀ z, (model p).feasible z →
      quality (sum (model p).score y (model p).n) (sum (model p).score z (model p).n)""",
                "fun p hp _ _ run _ feasible => (model p).comparison (prefixLaws p hp) "
                "(comparisonLaws p hp) run feasible")

    def _finish(self):
        return "old"+".2"*(2*len(self.summary["equal_columns"])+self.summary["clauses"])
