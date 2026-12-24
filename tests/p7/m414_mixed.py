"""Propose rational MPS witnesses. Lean decodes the original bytes independently."""
from math import lcm, ceil
from fractions import Fraction
import z3

from core.mps import fingerprint
from formal.semantics import _literal
from tests.p7 import m412_bounds as bounds, sparse_rows
from tests.p7.m4_control import ROOT
from tests.p7.research_matrix import check, save


def propose(raw):
    cols,caps,rows = sparse_rows.read(raw)
    solver = z3.Solver()
    solver.set(rlimit=800000,timeout=5000)
    variables = {j:(z3.Int if marked else z3.Real)(f"x{j}") for j,marked in cols.values()}
    for name,(j,marked) in cols.items():
        solver.add(variables[j]>=0)
        if name in caps:
            check(caps[name]==("UP","1"),"need unit upper bound")
            solver.add(variables[j]<=1)
    def expr(row):
        return sum(int(c)*variables[j] for j,c in row.items() if j)
    cost, = [r for kind,r in rows.values() if kind=="N"]
    check(cost[0]==0,"objective offset")
    lower = 0
    for kind,r in rows.values():
        check(all(c==int(c) and (c>=0 if j else c<=0) for j,c in r.items()),"natural data only")
        if kind=="N":
            continue
        check(kind in ("G","E"),"unsupported sense")
        rhs = int(-r[0])
        solver.add(expr(r)==rhs if kind=="E" else expr(r)>=rhs)
        if all(c<=cost.get(j,0) for j,c in r.items() if j):
            lower = max(lower,rhs)
    objective = expr(cost)
    trace = []
    for _ in range(64):
        result = solver.check()
        if result!=z3.sat:
            break
        m = solver.model()
        def rational(x):
            return Fraction(str(m.eval(x,model_completion=True)))
        point = [rational(x) for x in variables.values()]
        value = rational(objective)
        d = lcm(*(x.denominator for x in point))
        trace.append(dict(point=[int(d*x) for x in point],den=d,cost=int(d*value)))
        # A strict rational descent can approach a limit forever. Demand
        # progress to the next eighth, without claiming completeness.
        solver.add(8*objective<=ceil(8*value)-1)
    check(trace,"no mixed witness")
    return dict(lower=lower,trace=trace,termination="limit" if result==z3.sat else "cutoff_"+str(result))


def certify(raw,proposal,out):
    point = proposal["trace"][-1]
    x,d,y = point["point"],point["den"],point["cost"]
    z = proposal["lower"]
    check(type(x) is list and all(type(v) is int and v>=0 for v in [*x,d,y,z]),"natural witness")
    names = ["ORProof.MixedNat.mono","ORProof.MixedNat.lower","feasibleCost","globalLower"]
    code = ["import Lean","import ORProof.Audit",(ROOT/"library/p7/MixedNat.lean").read_text(),
            "open ORProof.MixedNat","set_option maxRecDepth 20000","set_option maxHeartbeats 80000000",
            f"def model : Model := readMixedNat {_literal(raw.decode('ascii'))}",
            f"""theorem feasibleCost : feasible model {x} {d} = true ∧ dot model.cost {x} = {y} := by
  decide +kernel
theorem globalLower (xs : List Nat) (scale : Nat) (ok : feasible model xs scale = true) :
    {z} * scale ≤ dot model.cost xs :=
  lower model {z} (by decide +kernel) xs scale ok"""]
    return dict(bounds.audit(out,code,names),scope="original_rational_mixed",source=fingerprint(raw),
                lower=z*d,upper=y,scale=d)


def trial(raw,out):
    proposal = propose(raw)
    save(out/"witness.json",proposal)
    return certify(raw,proposal,out)
