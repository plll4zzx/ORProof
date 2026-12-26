"""Find exchange neighborhoods from repeated linking equalities in integer MPS data."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from math import comb
from pathlib import Path
from random import Random
from time import perf_counter

from orproof import packing, packing_proposal, rounding, sparse_bytes
from orproof.packing_search import add_rows, build, encoded, exact_cost, require, write


def components(data, removed):
    kinds,terms,_,bounds = data
    parent = list(range(len(bounds)))
    def find(j):
        while parent[j]!=j:
            parent[j] = parent[parent[j]]
            j = parent[j]
        return j
    for r,kind in kinds.items():
        if r in removed or kind=="N" or not terms[r]:
            continue
        j = find(next(iter(terms[r])))
        for k in terms[r]:
            parent[find(k)] = j
    groups = defaultdict(list)
    for j in range(len(bounds)):
        groups[find(j)].append(j)
    return list(groups.values())


def decompose(data):
    """Try disjoint families of equalities. Every proposed separator is checked."""
    kinds,terms,_,bounds = data
    families = defaultdict(list)
    for r,kind in kinds.items():
        if kind=="E" and len(terms[r])>=2 and len(set(terms[r].values()))==1:
            families[len(terms[r]),next(iter(terms[r].values()))].append(r)
    for (n,_),links in sorted(families.items(),key=lambda p:-len(p[1])*p[0][0]):
        if len(links)*n>len(bounds) or len({j for r in links for j in terms[r]})!=len(links)*n:
            continue
        blocks = components(data,set(links))
        owner = {j:i for i,block in enumerate(blocks) for j in block}
        active = {owner[j] for j in terms[links[0]]}
        if len(active)==n and all({owner[j] for j in terms[r]}==active for r in links):
            # Components outside the separator keep their incumbent values.
            return links,[blocks[i] for i in sorted(active)]
    raise ValueError("no disjoint linking family")


def restrict(data, x, free):
    """Substitute the incumbent outside free and preserve the objective constant."""
    kinds,terms,rhs,bounds = data
    if not free or sorted(set(free))!=free or free[0]<0 or free[-1]>=len(x):
        raise ValueError("invalid column map")
    pos = {j:i for i,j in enumerate(free)}
    rs,ts,bs = {},{},{}
    for r,kind in kinds.items():
        coeff = {pos[j]:v for j,v in terms[r].items() if j in pos}
        if coeff or kind=="N":
            rs[r] = kind
            ts[r] = coeff
            bs[r] = rhs.get(r,0)-sum(v*x[j] for j,v in terms[r].items() if j not in pos)
    return rs,ts,bs,[bounds[j] for j in free]


def tighten(data, obj, limit):
    """Retain every point with objective <= limit, including negative costs."""
    kinds,terms,rhs,bounds = data
    fees = terms[obj]
    floor = sum(min(a*bounds[j][0],a*bounds[j][1]) for j,a in fees.items())-rhs[obj]
    slack = limit-floor
    if slack<0:
        return None
    new = bounds.copy()
    for j,a in fees.items():
        lo,hi = bounds[j]
        if a>0:
            new[j] = lo,min(hi,lo+slack//a)
        elif a<0:
            new[j] = max(lo,hi-slack//(-a)),hi
    return kinds,terms,rhs,new


def groups(data, x, blocks, links, width, rounds, seed):
    kinds,terms,_,bounds = data
    fees, = [terms[r] for r in kinds if kinds[r]=="N"]
    cost = [sum(fees.get(j,0)*x[j]-min(fees.get(j,0)*lo,fees.get(j,0)*hi)
                for j in block for lo,hi in [bounds[j]]) for block in blocks]
    owner = {j:i for i,block in enumerate(blocks) for j in block}
    cover = [set() for _ in blocks]
    for r in links:
        for j in terms[r]:
            if x[j]:
                cover[owner[j]].add(r)
    rng = Random(seed)
    n = len(blocks)
    if not 2<=width<=n or rounds<1:
        raise ValueError("invalid neighborhood budget")
    # Bound the sampling effort even on families with very many blocks.
    if comb(n,width)<=10000:
        pool = list(combinations(range(n),width))
    else:
        pool = sorted({tuple(sorted(rng.sample(range(n),width))) for _ in range(10000)})
    def rank(g):
        diversity = sum(len(cover[i]^cover[j]) for i,j in combinations(g,2))
        return -sum(cost[i] for i in g),-diversity,rng.random()
    order = sorted(pool,key=rank)
    return order[:rounds]


def restore(data, obj, x, free, local, values):
    if len(values)!=len(free):
        raise ValueError("wrong local point length")
    y = x.copy()
    for j,v in zip(free,values,strict=True):
        y[j] = v
    value = exact_cost(data,y,obj)
    if exact_cost(local,values,obj)!=value:
        raise ValueError("inconsistent restoration")
    return y,value


def search(data,x,width,rounds,seed,deadline,record):
    import highspy
    links,blocks = decompose(data)
    obj, = [r for r,kind in data[0].items() if kind=="N"]
    u = exact_cost(data,x,obj)
    order = groups(data,x,blocks,links,width,rounds,seed)
    record(dict(links=links,blocks=blocks,order=order,upper=u,
                fixed_outside=len(x)-sum(map(len,blocks))))
    for i,group in enumerate(order):
        if perf_counter()>=deadline:
            record(dict(status="budget exhausted",iteration=i))
            break
        free = sorted(j for b in group for j in blocks[b])
        local = restrict(data,x,free)
        if exact_cost(local,[x[j] for j in free],obj)!=u:
            raise ValueError("restricted incumbent")
        step = dict(iteration=i,group=group,free=free,previous=u,incumbent=packing.digest(encoded(x)))
        reduced = tighten(local,obj,u-1)
        if reduced is None:
            record(dict(step,status="box excludes local improvement"))
            continue
        h,_,_ = build(reduced,seed,True)
        add_rows(h,[(reduced[1][obj],-highspy.kHighsInf,u-1+reduced[2][obj])])
        seconds = (deadline-perf_counter())/(len(order)-i)
        if seconds<=0:
            record(dict(step,status="budget exhausted"))
            break
        require(h.setOptionValue("time_limit",seconds))
        h.run()
        result = h.getSolution()
        step.update(status=str(h.getModelStatus()),budget=seconds)
        if result.value_valid:
            y,z = restore(data,obj,x,free,reduced,[round(v) for v in result.col_value])
            if z>=u:
                raise ValueError("violated local cutoff")
            step.update(changes=[[j,y[j]] for j in free if y[j]!=x[j]],candidate=z)
            x,u = y,z
        record(step)
    return x,u


def main():
    import highspy
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("model","point","certificate"):
        p.add_argument(name,type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--width",type=int,default=2)
    p.add_argument("--rounds",type=int,default=30)
    p.add_argument("--seconds",type=int,default=240)
    p.add_argument("--seed",type=int,default=17)
    a = p.parse_args()
    if min(a.width,a.rounds,a.seconds)<1:
        p.error("positive budgets required")
    start = perf_counter()
    a.out.mkdir(parents=True,exist_ok=False)
    raw,point,cert = [packing.read(f) for f in (a.model,a.point,a.certificate)]
    rounding.encode(cert,raw)
    meta = dict(model=packing.digest(raw),point=packing.digest(point),certificate=packing.digest(cert),
                program=packing.digest(Path(__file__).read_bytes()),highs=highspy.Highs().version(),
                seconds=a.seconds,seed=a.seed,rounds=a.rounds,width=a.width,threads=1)
    write(a.out/"input.json",encoded(meta))
    def record(event):
        line = json.dumps(dict(event,seconds=perf_counter()-start),allow_nan=False)
        with (a.out/"trace.jsonl").open("a",encoding="utf8") as f:
            print(line,file=f)
        print({k:v for k,v in event.items() if k not in ("free","blocks","links","changes","order")},flush=True)

    empty = encoded(dict(model_sha256=meta["model"],weights={},scale=1,triangles=[]))
    names,x,*_ = sparse_bytes.prepare(raw,point,empty)
    y,u = search(packing_proposal.parse(raw),x,a.width,a.rounds,a.seed,start+a.seconds,record)
    candidate = (f"=obj= {u}\n"+"".join(f"{name} {v}\n" for name,v in zip(names,y,strict=True))).encode()
    write(a.out/"point.sol",candidate)
    result = rounding.check(raw,candidate,cert)
    if result["upper"]!=u:
        raise ValueError("inconsistent objective after independent replay")
    result.update(input=packing.digest((a.out/"input.json").read_bytes()),
                  trace=packing.digest((a.out/"trace.jsonl").read_bytes()),
                  seconds=perf_counter()-start,program_correspondence="open")
    write(a.out/"runtime.json",encoded(result))
    print(result,flush=True)


if __name__=="__main__":
    main()
