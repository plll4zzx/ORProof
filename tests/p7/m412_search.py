"""Enumerate arithmetic circuits up to a size budget and synthesize zero lemmas."""
from itertools import product
from tests.p7 import m411 as lab
from tests.p7.research_matrix import check
from tests.p7.m412_native import Native, execute, reference


def evaluate(term, h, g):
    if term == "h":
        return h
    if term == "g":
        return g
    op,a,b = term
    check(op in ("+","*"),"operator")
    x,y = evaluate(a,h,g),evaluate(b,h,g)
    return x+y if op=="+" else x*y


def enumerate_terms(contexts, size):
    """Prune equivalent observations, not unobserved tasks. No proof is reused here."""
    levels, seen = {}, set()
    for n in range(1,size+1):
        group = levels[n] = []
        candidates = ["h","g"] if n==1 else [
            [op,x,y] for i in range(1,n//2+1)
            for op,x,y in product(("+","*"),levels[i],levels[n-i]) if i<n-i or str(x)<=str(y)]
        for term in candidates:
            signature = tuple(evaluate(term,h,g) for h,g in contexts)
            if signature not in seen:
                group.append(term)
                seen.add(signature)
                yield term


def compile_term(tree):
    """Lower shared subexpressions once. Construct a lemma for each introduced local."""
    nodes, cache = [], {}
    def lower(t):
        if t in ("h","g"):
            return ("hits[i]" if t=="h" else "gaps[i]",t)
        check(type(t) is list and len(t)==3 and t[0] in ("+","*"),"bad arithmetic node")
        key = str(t)
        if key not in cache:
            op,left,right = t
            a,x = lower(left)
            b,y = lower(right)
            name = f"part{len(nodes)}"
            nodes.append((name, f"{a} {op} {b}", f"({x} {op} {y})"))
            cache[key] = (name,nodes[-1][2])
        return cache[key]

    output, expr = lower(tree["term"])
    text = lab.SESSION.read_text(encoding="utf8")
    start,loop = text.split("  while ")
    head,tail = loop.split("    if best <")
    return (start+"".join(f"  state {name} = 0\n" for name,_,_ in nodes)
            +"  while "+head+"".join(f"    update {name} = {rhs}\n" for name,rhs,_ in nodes)
            +f"    if best < {output}\n      update best = {output}, selected = column + 2\n"
            +"    update i ="+tail.split("    update i =")[1]),expr,nodes


def derive(tree):
    """The zero set of a nonnegative sum or product depends only on zero flags."""
    term = tree["term"]
    zeros = [[h,g] for h,g in product((0,1), repeat=2) if not evaluate(term,h,g)]
    missing = [[h,g] for h,g in product((0,1), repeat=2)
               if ([h,g] in zeros) != (h==0)]
    return dict(zeroPatterns=zeros, failures=missing,
                used=[i for i,pair in enumerate(([1,0],[0,1])) if pair in missing])


def family(tree, used):
    _,expr,nodes = compile_term(tree)
    conditions = ["h ≤ g","(h = 0 → g = 0)"]
    hyps = "".join(conditions[i]+" → " for i in used)
    args = "".join(" "+["le","zero"][i] for i in used)
    facts = ["open ORProof.Feedback", f"def score : Score := fun h g => {expr}"]
    for name,_,term in nodes:
        # Infer a zero predicate from its truth table; ask Lean to prove it for all naturals.
        sub = next(t for t in terms(tree["term"]) if lean(t)==term)
        zeros = derive(dict(term=sub))["zeroPatterns"]
        goal = " ∨ ".join(f"({'h ≠ 0' if a else 'h = 0'} ∧ {'g ≠ 0' if b else 'g = 0'})" for a,b in zeros)
        facts.extend([f"theorem zero_{name} (h g : Nat) : {term} = 0 ↔ {goal} := by",
                      "  simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero]; omega",
                      f"run_cmd ORProof.audit `zero_{name}"])
    body = f"rw [zero_{nodes[-1][0]}]; " if nodes else ""
    facts.append(f"""theorem detected (h g : Nat) : {hyps}(score h g = 0 ↔ h = 0) := by
  unfold score
  {body}omega
theorem faithfulScore : Faithful score := fun h g le zero => detected h g{args}
theorem familyRun (t : Task) (solve : Separation.Active → Separation.Answer)
    (v : valid t = true)
    (oracle : ∀ a, Separation.Admissible t a → Requested (Separation.restrict t a) (solve a))
    (a : Separation.Active) (init : Separation.Admissible t a) :
    Loop.Within (policy t solve score) (Requested t)
      (Separation.missing a t.scenarios + 1) a :=
  bounded t solve score faithfulScore v oracle a init""")
    return "\n".join(facts)


def terms(t):
    yield t
    if type(t) is list:
        yield from terms(t[1])
        yield from terms(t[2])


def lean(t):
    return t if type(t) is str else f"({lean(t[1])} {t[0]} {lean(t[2])})"


def search(models, size=5):
    contexts = set()
    for m in models:
        _,point,_ = lab.port(m,None,1,1000)
        d = lab.ctl.feedback(m,point)
        contexts.update(zip(d["hits"],d["gaps"]))
    table, cache = [], {}
    for expr in enumerate_terms(sorted(contexts),size):
        tree = dict(term=expr)
        src,_,nodes = compile_term(tree)
        native = Native(src)
        rows = []
        for j,model in enumerate(models):
            def ask(m,active,cmd,ms):
                key = (j,tuple(s["name"] for s in active or []),cmd)
                if key not in cache:
                    cache[key] = lab.port(m,active,cmd,ms)
                return cache[key]
            try:
                run = execute(model,native,serve=ask)
                reference(native,run)
                check(not lab.semantics.source_value(model,run["history"][-1]["point"])[0],"unfinished")
                rows.append(dict(moves=run["moves"],steps=run["steps"]))
            except ValueError as e:
                rows.append(dict(error=str(e)))
        table.append(dict(tree=tree,operations=len(nodes),rows=rows,
                          failed=sum("error" in r for r in rows),
                          edits=sum(len(r["moves"])-2 for r in rows if "moves" in r)))
    return sorted(table,key=lambda x:(x["failed"],x["edits"],x["operations"]))
