"""Grow decision trees from observed violation counts. No candidate authorizes a result."""
from itertools import combinations
from core.math import identity
from tests.p7 import m411 as lab
from tests.p7.research_matrix import check
from tests.p7 import m414_control as control


def test(k, lean):
    check(type(k) is int, "invalid test")
    field = ("h" if lean else "hits[i]") if k >= 0 else ("g" if lean else "gaps[i]")
    return f"{field} {'≤' if lean else '<='} {abs(k)}"


def render(tree, lean=False):
    h, g = ("h", "g") if lean else ("hits[i]", "gaps[i]")
    if control.bands(tree) and lean:
        return control.expression(tree[1])
    if tree == "positive" and lean:
        return "(if h = 0 then 0 else 1)"
    if isinstance(tree, int):
        check(0 <= tree < 4, "unknown term")
        return (h, g, f"({h} + {g})", f"(2 * {g})")[tree]
    threshold, left, right = tree
    return f"(if {test(threshold, True)} then {render(left, True)} else {render(right, True)})"


def program(tree):
    def block(node, indent):
        if isinstance(node, int):
            term = render(node)
            return [indent+"if best < "+term, indent+"  update best = "+term+", selected = column + 2"]
        k, left, right = node
        return [indent+"if "+test(k, False), *block(left, indent+"  "),
                indent+"else", *block(right, indent+"  ")]

    text = lab.SESSION.read_text(encoding="utf8")
    first, tail = text.split("    if best <")
    _, last = tail.split("    update i =")
    return first+"\n".join(block(tree, "    "))+"\n    update i ="+last


def grow(models, depth=2):
    """Memoize restricted proposals by ordered scenario prefix across candidate trees."""
    cache, population, seen = {}, [], set()
    contexts, gaps = set(), set()

    def evaluate(tree):
        policy = lab.ctl.compile_policy(program(tree))
        counts, moves = [], []
        for j, model in enumerate(models):
            def ask(m, active, cmd, ms):
                key = j, tuple(s["name"] for s in active or []), cmd
                if key not in cache:
                    cache[key] = lab.port(m, active, cmd, ms)
                return cache[key]
            try:
                history, calls = lab.execute(model, policy, serve=ask)
                failed, _ = lab.semantics.source_value(model, history[-1]["point"])
                check(not failed, "unfinished")
                counts.append(len(history)-1)
                moves.append([c["move"] for c in calls])
                contexts.update(calls[-1]["data"]["hits"])
                gaps.update(g for g in calls[-1]["data"]["gaps"] if g)
            except ValueError:
                counts.append(None)
                moves.append([])
        return dict(tree=tree, program=policy[0].id, edits=counts, moves=moves)

    def rank(row):
        return (sum(x is None for x in row["edits"]), sum(x or 0 for x in row["edits"]),
                len(str(row["tree"])))

    check(models and depth >= 1, "empty search")
    frontier = list(range(4))
    for level in range(depth+1):
        batch = []
        for tree in frontier:
            key = identity("feedback.tree", tree)
            if key in seen:
                continue
            seen.add(key)
            batch.append(evaluate(tree))
        population.extend(batch)
        if not batch:
            break
        if level == depth:
            break
        pool = [r["tree"] for r in sorted(batch, key=rank)[:4]]
        thresholds = [k for k in sorted(contexts) if 0 < k < max(contexts)]
        if gaps:
            thresholds.append(-sorted(gaps)[len(gaps)//2])
        frontier = [(k,a,b) for k in thresholds
                    for t in pool for leaf in range(4) if t != leaf for a,b in ((t,leaf),(leaf,t))]
    return sorted(population, key=rank)


def learn(tree):
    """Counterexamples to zero detection guide selection of summary facts.

    Z3 proposes a sufficient subset. The final module must prove it in Lean.
    """
    import z3
    h, g = z3.Ints("h g")

    def score(t):
        if control.bands(t):
            return control.expression(t[1],g)
        if t == "positive":
            return z3.If(h == 0, 0, 1)
        if isinstance(t, int):
            return (h,g,h+g,2*g)[t]
        k, left, right = t
        return z3.If((h if k >= 0 else g) <= abs(k), score(left), score(right))

    facts = [h <= g, z3.Implies(h == 0, g == 0)]
    attempts = []
    for n in range(3):
        for subset in combinations(range(2), n):
            solver = z3.Solver()
            solver.add(h >= 0, g >= 0, (score(tree) == 0) != (h == 0), *[facts[i] for i in subset])
            result = solver.check()
            if result == z3.unsat:
                return dict(used=list(subset), failures=attempts)
            check(result == z3.sat, "unknown premise")
            attempts.append(dict(premises=list(subset), counterexample=[solver.model().eval(x).as_long()
                                                                       for x in (h,g)]))
    raise ValueError("no sufficient premises")


def family(tree, used):
    term = render(tree, True)
    facts = ["h ≤ g", "(h = 0 → g = 0)"]
    assumptions = "".join(facts[i]+" → " for i in used)
    args = "".join(" "+["le","zero"][i] for i in used)
    return f"""
open ORProof.Feedback
def score : Score := fun h g => {term}
theorem detected (h g : Nat) : {assumptions}(score h g = 0 ↔ h = 0) := by
  unfold score
  repeat' first | omega | split
theorem faithfulScore : Faithful score := fun h g le zero => detected h g{args}
theorem familyRun (t : Task) (solve : Separation.Active → Separation.Answer)
    (v : valid t = true)
    (oracle : ∀ a, Separation.Admissible t a → Requested (Separation.restrict t a) (solve a))
    (a : Separation.Active) (init : Separation.Admissible t a) :
    Loop.Within (policy t solve score) (Requested t)
      (Separation.missing a t.scenarios + 1) a :=
  bounded t solve score faithfulScore v oracle a init
"""
