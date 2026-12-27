"""Compare unrestricted search and recovery on the support of priced solutions.

A solver estimate, even with zero reported gap, is never a proof obligation
discharge. Recheck the restored incumbent independently with the Lean runtime.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from math import isfinite
from pathlib import Path
from time import perf_counter

from orproof import packing, packing_proposal, packing_search as ps, rounding, sparse_bytes
from tests.p7 import block_neighborhood as bn


def priced_support(data,x,dual,scale,seed,deadline,limit,record):
    kinds,terms,rhs,bounds = data
    obj, = [r for r in kinds if kinds[r]=="N"]
    links,_ = bn.decompose(data)
    parts = bn.components(data,set(links))
    owner = {j:b for b,js in enumerate(parts) for j in js}
    byblock = defaultdict(list)
    for r,kind in kinds.items():
        if kind=="N" or r in links:
            continue
        ids = {owner[j] for j in terms[r]}
        if len(ids)!=1:
            raise ValueError("expected local rows")
        byblock[ids.pop()].append(r)
    prices = {r:round(Fraction(scale*dual["weights"].get(r,0),dual["scale"])) for r in links}
    adjust = [scale*terms[obj].get(j,0) for j in range(len(bounds))]
    offset = -scale*rhs.get(obj,0)
    for r,w in prices.items():
        offset += w*rhs.get(r,0)
        for j,v in terms[r].items():
            adjust[j] -= w*v
    record(dict(event="pricing",prices=prices,scale=scale,offset=offset,count=len(parts)))
    total = offset
    counts = Counter()
    free = set()
    for i,js in enumerate(parts):
        names = byblock[i]
        local = {j:p for p,j in enumerate(js)}
        model = ({r:kinds[r] for r in [obj,*names]},
                 {obj:{p:adjust[j] for p,j in enumerate(js)},
                  **{r:{local[j]:a for j,a in terms[r].items()} for r in names}},
                 {r:rhs.get(r,0) for r in names},[bounds[j] for j in js])
        h,_,_ = ps.build(model,seed,True)
        remaining = deadline-perf_counter()
        if remaining<=0:
            total = None
            break
        ps.require(h.setOptionValue("time_limit",min(limit,remaining)))
        ps.require(h.setOptionValue("mip_rel_gap",0.0))
        h.run()
        sol = h.getSolution()
        status = str(h.getModelStatus()).split(".")[-1]
        counts[status] += 1
        point = [round(v) for v in sol.col_value] if sol.value_valid else None
        fee = ps.exact_cost(model,point,obj) if point is not None else None
        if point is not None:
            free.update(j for j,v in zip(js,point,strict=True) if x[j]!=v)
        if total is not None and status=="kOptimal" and fee is not None:
            total += fee
        else:
            total = None
        db = h.getInfo().mip_dual_bound
        record(dict(event="block",index=i,cols=js,status=status,point=point,fee=fee,
                    observed_dual=db if isfinite(db) else None))
    record(dict(event="observations",scope="solver_only",counts=dict(counts),numerator=total,
                scale=scale,free=sorted(free)))
    return sorted(free)


def expand_links(data,free):
    """Reopen alternatives on touched linking equalities, keeping other blocks fixed."""
    links,_ = bn.decompose(data)
    changed = set(free)
    expanded = changed.copy()
    for r in links:
        if not changed.isdisjoint(data[1][r]):
            expanded.update(data[1][r])
    return sorted(expanded)


def recover(data,x,free,seed,deadline,record):
    obj, = [r for r,kind in data[0].items() if kind=="N"]
    u = ps.exact_cost(data,x,obj)
    if not free or perf_counter()>=deadline:
        record(dict(event="stopped",reason="empty support" if not free else "budget"))
        return x,u
    local = bn.restrict(data,x,free)
    h,_,_ = ps.build(local,seed,True)
    ps.require(h.setSolution(len(free),list(range(len(free))),[x[j] for j in free]))
    budget = deadline-perf_counter()
    if budget<=0:
        record(dict(event="stopped",reason="budget"))
        return x,u
    ps.require(h.setOptionValue("time_limit",budget))
    h.run()
    sol = h.getSolution()
    y,v = x,u
    if sol.value_valid:
        y,v = bn.restore(data,obj,x,free,local,[round(a) for a in sol.col_value])
    record(dict(event="restore",status=str(h.getModelStatus()),variables=len(free),
                incumbent=u,value=v,valid=sol.value_valid,changes=[[j,y[j]] for j in free if x[j]!=y[j]]))
    return (y,v) if v<u else (x,u)


def main():
    import highspy
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("model","point","warm","out"):
        p.add_argument(name,type=Path)
    p.add_argument("--method",choices=["direct","priced","expanded"],required=True)
    p.add_argument("--seconds",type=int,default=180)
    p.add_argument("--seed",type=int,default=17)
    a = p.parse_args()
    if a.seconds<1:
        p.error("positive search budget required")
    a.out.mkdir(parents=True,exist_ok=False)
    raw,point,warm = [packing.read(f) for f in (a.model,a.point,a.warm)]
    rounding.encode(warm,raw)
    settings = dict(method=a.method,scope="guided_search",seconds=a.seconds,threads=1,seed=a.seed,
                    model=packing.digest(raw),point=packing.digest(point),warm=packing.digest(warm),
                    program=packing.digest(Path(__file__).read_bytes()),highs=highspy.Highs().version(),
                    lp_limit=45,local_limit=4,pricing_fraction=0.8,scale=100)
    ps.write(a.out/"settings.json",ps.encoded(settings))
    def record(event):
        with (a.out/"events.jsonl").open("a",encoding="utf8") as f:
            print(json.dumps(dict(event,elapsed=perf_counter()-start),allow_nan=False),file=f)
    empty = ps.encoded(dict(model_sha256=settings["model"],weights={},scale=1,triangles=[]))
    names,x,*_ = sparse_bytes.prepare(raw,point,empty)
    data = packing_proposal.parse(raw)
    start = perf_counter()
    if a.method=="direct":
        free = list(range(len(x)))
    else:
        end = start+settings["pricing_fraction"]*a.seconds
        dual = ps.lower(raw,data,"rows",a.seed,min(start+settings["lp_limit"],end),0,0,0,record)
        ps.write(a.out/"dual.json",ps.encoded(dual))
        free = priced_support(data,x,dual,settings["scale"],a.seed,end,float(settings["local_limit"]),record)
        if a.method=="expanded":
            before = free
            free = expand_links(data,free)
            record(dict(event="expand",previous=len(before),free=free))
    y,u = recover(data,x,free,a.seed,start+a.seconds,record)
    elapsed = perf_counter()-start
    candidate = (f"=obj= {u}\n"+"".join(f"{name} {v}\n" for name,v in zip(names,y,strict=True))).encode()
    ps.write(a.out/"point.sol",candidate)
    result = rounding.check(raw,candidate,warm)
    if result["upper"]!=u:
        raise ValueError("inconsistent restored objective")
    result.update(search_seconds=elapsed,including_check=perf_counter()-start,
                  trace=packing.digest((a.out/"events.jsonl").read_bytes()),method=a.method,
                  program_correspondence="open")
    ps.write(a.out/"runtime.json",ps.encoded(result))
    print(result)


if __name__=="__main__":
    main()
