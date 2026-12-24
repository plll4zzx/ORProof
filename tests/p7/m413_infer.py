"""Mine mutually inductive relations. Z3 filters guesses, Lean checks the surviving clauses."""
from itertools import combinations, permutations
import z3
from tests.p7.research_matrix import check
from tests.p7 import m414_control as control


def discover(plan):
    # n is the number of consumed scores. m is their ghost maximum.
    n,s,b,m,x = z3.Ints("n s b m x")
    offset = plan["offset"]
    short = plan["score"] == "positive"
    variables = [n,s,m] if short else [n,s,b,m]
    take = z3.And(s==0, x>0) if short else x>b
    step = [(n,n+1),(s,z3.If(take,n+offset,s)),(m,z3.If(m<x,x,m))]
    if not short:
        step.append((b,z3.If(take,x,b)))
    facts = {}
    for u,v in combinations(variables,2):
        facts[f"{u} = {v}"] = u==v
        facts[f"{u} = 0 ↔ {v} = 0"] = (u==0)==(v==0)
    for u,v in permutations(variables,2):
        for k in range(3):
            facts[f"{u} ≤ {v} + {k}"] = u<=v+k
    for u in variables:
        for k in (1,2):
            facts[f"{u} = 0 ∨ {k} < {u}"] = z3.Or(u==0,k<u)
    goal = z3.And((s==0)==(m==0),s<=n+offset-1,z3.Or(s==0,offset<=s))
    solver = z3.Solver()
    solver.add(x>=0,*[u>=0 for u in variables])
    def counter(clauses, conclusion):
        solver.push()
        solver.add(*[facts[k] for k in clauses],z3.Not(conclusion))
        result = solver.check()
        check(result!=z3.unknown,"unknown induction query")
        model = solver.model() if result==z3.sat else None
        solver.pop()
        return model
    active = list(facts)
    rejected = []
    post = {k:z3.substitute(v,*step) for k,v in facts.items()}
    while True:
        witness = counter(active,z3.And(*[post[k] for k in active]))
        if witness is None:
            break
        bad = [k for k in active if z3.is_false(witness.eval(post[k],model_completion=True))]
        check(bad,"missing counterexample")
        rejected.append(dict(removed=bad,state={str(u):witness.eval(u).as_long() for u in variables+[x]}))
        active = [k for k in active if k not in bad]
    check(counter(active,goal) is None,"incomplete grammar")
    for key in reversed(active):
        small = [k for k in active if k!=key]
        if counter(small,z3.And(goal,*[post[k] for k in small])) is None:
            active = small
    return dict(candidates=len(facts),rejected=rejected,clauses=active)


def emit(plan, clauses, history=(), moves=()):
    offset = plan["offset"]
    check(offset in (1,2),"invalid encoding")
    short = plan["score"]=="positive"
    condition = "s = 0 ∧ 0 < x" if short else "b < x"
    new_best = "b" if short else "(if b < x then x else b)"
    formula = " ∧ ".join("("+c+")" for c in clauses) or "True"
    names = ["startFold","stepFold","exitFold","allPrefixes"]
    source = f"""
def invFold (n s b m : Nat) : Prop := {formula}
theorem startFold : invFold 0 0 0 0 := by unfold invFold; omega
theorem stepFold (n s b m x : Nat) (h : invFold n s b m) :
    invFold (n+1) (if {condition} then n+{offset} else s)
      {new_best} (if m < x then x else m) := by
  unfold invFold at *
  repeat' first | omega | split
theorem exitFold (n s b m : Nat) (h : invFold n s b m) :
    (s = 0 ↔ m = 0) ∧ (s ≠ 0 → {offset} ≤ s ∧ s ≤ n + {offset-1}) := by
  unfold invFold at h
  omega
def reduceScores (xs : List Nat) (n s b m : Nat) :=
    xs.foldl (fun (a : Nat × Nat × Nat × Nat) x =>
      let (n,s,b,m) := a
      (n+1, if {condition} then n+{offset} else s,
        {new_best}, if m < x then x else m)) (n,s,b,m)
theorem allPrefixes (xs : List Nat) (n s b m : Nat) (h : invFold n s b m) :
    let r := reduceScores xs n s b m
    invFold r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  induction xs generalizing n s b m with
  | nil => exact h
  | cons x xs ih => exact ih _ _ _ _ (stepFold n s b m x h)
"""
    for i,(row,move) in enumerate(zip(history,moves,strict=True)):
        names.append(f"foldAction{i}")
        source += f"""
def scores{i} := original.scenarios.map
  (weight score (some ({row['point']}, ({row['cost']} : Int))))
theorem foldAction{i} :
    let r := reduceScores scores{i} 0 0 0 0
    (if r.2.1 = 0 then 0 else r.2.1 + {2-offset}) = {move} ∧
    (r.2.1 = 0 ↔ r.2.2.2 = 0) := by
  exact ⟨by decide +kernel,
    (exitFold _ _ _ _ (allPrefixes scores{i} 0 0 0 0 startFold)).1⟩
"""
    source += "".join(f"run_cmd ORProof.audit `{k}\n" for k in names)
    if control.bands(plan["score"]):
        proof,labels = control.suffix(plan["score"][1])
        source += proof
        names.extend(labels)
    return source,names
