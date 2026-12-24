"""Grow comparison trees, propose a stopping guard, emit an arbitrary-suffix proof."""
from functools import lru_cache
from bisect import bisect_left
import z3
from tests.p7.research_matrix import check


def grow(samples, cuts):
    """Minimum weighted path length over all ordered binary trees for these ranks."""
    check(cuts and cuts[0]==0 and cuts==sorted(set(cuts)),"noncanonical cut points")
    frequencies = [1]*(len(cuts)+1)
    for x in samples:
        frequencies[bisect_left(cuts,x)] += 1
    @lru_cache(None)
    def solve(i,j):
        if i==j:
            return 0,i
        def split(k):
            a,left = solve(i,k)
            b,right = solve(k+1,j)
            return a+b+sum(frequencies[i:j+1]),[cuts[k],left,right]
        return min(map(split,range(i,j)),key=lambda pair:pair[0])
    return solve(0,len(cuts))[1]


def bands(score):
    return isinstance(score,list) and len(score)==2 and score[0]=="bands"


def expression(tree, gap=None):
    if type(tree) is int:
        check(0<=tree<=64,"rank range")
        return str(tree) if gap is None else z3.IntVal(tree)
    check(type(tree) is list and len(tree)==3 and type(tree[0]) is int and tree[0]>=0,"branch")
    cut,l,r = tree
    a,b = expression(l,gap),expression(r,gap)
    if gap is None:
        return f"(if g ≤ {cut} then {a} else {b})"
    return z3.If(gap<=cut,a,b)


def discover(tree):
    """Refute unsafe cutoffs by finding a suffix element that can still win."""
    g,b = z3.Ints("gap incumbent")
    value = expression(tree,g)
    attempts = []
    threshold = 0
    while True:
        solver = z3.Solver()
        solver.add(g>=0,b>=threshold,value>b)
        result = solver.check()
        if result==z3.unsat:
            break
        check(result==z3.sat,"unknown bound")
        model = solver.model()
        gap = model.eval(g,model_completion=True).as_long()
        new = model.eval(value).as_long()
        attempts.append(dict(threshold=threshold,gap=gap,score=new))
        threshold = new
    check(attempts,"zero score")
    return dict(stop=threshold,counterexamples=attempts)


def program(plan):
    tree = plan["score"][1]
    stop = discover(tree)["stop"]
    check(plan["offset"]==1 and plan["nested"] and plan["lanes"]==1,"unsupported band layout")
    lines = ["program v1","algorithm Adaptive() implements host","  if n == 0","    return move = 1",
             "  state i = 0","  state column = 0","  state selected = 0","  state best = 0",
             "  state bound = loaded","  while i < n invariant i <= n decreases n - i",
             "    while column < loaded invariant column <= loaded decreases loaded - column"]
    def branch(t,indent):
        if type(t) is list:
            k,l,r = t
            lines.append(indent+f"if gaps[i] <= {k}")
            branch(l,indent+"  ")
            lines.append(indent+"else")
            branch(r,indent+"  ")
        elif t >= stop:
            lines.append(indent+f"update selected = column + 1, best = {t}, column = loaded, i = bound")
        else:
            if t:
                lines.extend([indent+f"if best < {t}",indent+f"  update best = {t}, selected = column + 1"])
            lines.append(indent+"update i = i + 1, column = column + 1")
    branch(tree,"      ")
    lines += ["    if selected == 0","      return move = 0","    if i == n",
              "      return move = selected + 1",
              "    update selected = 0, best = 0, column = 0, bound = bound + loaded",
              "  return move = 0"]
    return "\n".join(lines)+"\n"


def suffix(tree):
    guard = discover(tree)
    top = guard["stop"]
    witness = guard["counterexamples"][-1]["gap"]
    names = ["scoreCeiling","absorbing","jumpSound","skipExactly"]
    code = f"""
theorem scoreCeiling (h g : Nat) : score h g ≤ {top} := by
  unfold score
  repeat' first | omega | split

def streamScores (xs : List (Nat × Nat)) := xs.map fun p => score p.1 p.2

theorem absorbing (xs : List (Nat × Nat)) (n s b m : Nat) (large : {top} ≤ b) :
    let r := reduceScores (streamScores xs) n s b m
    r.2.1 = s ∧ r.2.2.1 = b := by
  induction xs generalizing n m with
  | nil => exact ⟨rfl,rfl⟩
  | cons p xs ih =>
    have no : ¬ b < score p.1 p.2 := Nat.not_lt.mpr (Nat.le_trans (scoreCeiling _ _) large)
    simp only [streamScores, List.map_cons, reduceScores, List.foldl_cons, if_neg no]
    exact ih _ _

theorem jumpSound (tail : List (Nat × Nat)) (n s b m h g : Nat)
    (prior : b < {top}) (hit : score h g = {top}) :
    let r := reduceScores (streamScores ((h,g)::tail)) n s b m
    r.2.1 = n+1 ∧ r.2.2.1 = {top} := by
  simp only [streamScores, List.map_cons, reduceScores, List.foldl_cons, hit, if_pos prior]
  exact absorbing tail (n+1) (n+1) {top} (if m < {top} then {top} else m) (by decide)

theorem skipExactly (n s b m : Nat) :
    (∀ xs : List (Nat × Nat), (reduceScores (streamScores xs) n s b m).2.2.1 = b) ↔
    {top} ≤ b := by
  constructor
  · intro all
    have step := all [(1,{witness})]
    have attain : score 1 {witness} = {top} := by decide +kernel
    simp only [streamScores, List.map_cons, List.map_nil, reduceScores, List.foldl_cons,
      List.foldl_nil, attain] at step
    split at step <;> omega
  · intro h xs
    exact (absorbing xs n s b m h).2
"""
    return code+"".join(f"run_cmd ORProof.audit `{k}\n" for k in names),names
