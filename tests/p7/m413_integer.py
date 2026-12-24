"""Propose improving lattice moves. Only original-model Lean results count."""
from itertools import combinations, product
from math import gcd
from tests.p7 import m412_bounds as bounds, sparse_fixed as sf
from tests.p7.research_matrix import check, save


def descend(model, initial, limit=128):
    """Line search in primitive directions of support at most two."""
    x = initial.copy()
    c = model["objective"]
    def dot(a):
        return sum(u*v for u,v in zip(a,x,strict=True))
    rows = []
    for group in model["scenarios"]:
        for row in group["rows"]:
            sign = 1 if row["sense"]=="le" else -1
            rows.append(([sign*k for k in row["coefficients"]],sign*row["rhs"]))
    free = []
    for j,v in enumerate(model["variables"]):
        a = [0]*len(x)
        a[j] = 1
        rows.extend([(a,v["hi"]),([-k for k in a],-v["lo"])])
        if v["lo"]!=v["hi"]:
            free.append(j)
    slack = [b-dot(a) for a,b in rows]
    check(min(slack)>=0 and model["direction"]=="minimize","need feasible start and minimization")
    moves = []
    for size in (1,2):
        for cols in combinations(free,size):
            for step in product((-3,-2,-1,1,2,3),repeat=size):
                if gcd(*step)!=1:
                    continue
                def change(a):
                    return sum(a[j]*v for j,v in zip(cols,step))
                delta = change(c)
                if delta<0:
                    gradient = [change(a) for a,_ in rows]
                    moves.append((delta,cols,step,gradient,[(j,k) for j,k in enumerate(gradient) if k>0]))
    trace = []
    for _ in range(limit):
        gain = 0
        for delta,cols,step,gradient,positive in moves:
            length = min(slack[j]//v for j,v in positive)
            if -delta*length>gain:
                gain = -delta*length
                best = cols,step,gradient,length
        if not gain:
            break
        cols,step,gradient,length = best
        for j,v in zip(cols,step):
            x[j] += length*v
        slack = [s-length*d for s,d in zip(slack,gradient)]
        trace.append(dict(columns=list(cols),step=list(step),length=length,gain=gain))
    return dict(point=x,value=dot(c)+model["constant"],moves=trace)


def improve(p, proposal, out):
    model = sf.reify(sf.compile_task(p,proposal))
    path = descend(model,[sf.RADIX,*proposal["incumbent"]])
    save(out/"path.json",path)
    cert = bounds.dual(model)
    save(out/"prices.json",cert)
    return bounds.sparse(p,proposal,cert,out,witness=path)
