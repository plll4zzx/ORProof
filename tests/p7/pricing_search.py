"""Public, guided LP pricing experiment. Output is an untrusted proposal."""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import ceil, lcm
from pathlib import Path
from random import Random
from time import perf_counter

from orproof import packing, packing_search as ps, rounding_search, split_search
from tests.p7 import block_neighborhood


def separate_local(h, js, ids, rows, bounds, cuts, seed, rounds, record):
    """Propose half-integral rows on the *priced* relaxation of one block.

    Local solver row numbers must never escape into the global proof. Keep
    the original equality orientation and lift both parents and box choices.
    """
    import highspy
    col = {j:i for i,j in enumerate(js)}
    domain = [bounds[j] for j in js]
    local = [({col[j]:c for j,c in rows[i][0].items()},rows[i][1]) for i in ids]
    seen = set()
    for step in range(rounds):
        x = h.getSolution().col_value
        pending = []
        for src,upper in rounding_search.tight_groups(local,domain,x,seed+step,6):
            a,b = rounding_search.derive(local,src,set(upper),domain)
            key = (tuple(sorted(a.items())),b)
            if key not in seen and sum(x[j]*v for j,v in a.items())>b+1e-7:
                pending.append((len(a),src,upper,a,b))
                seen.add(key)
        if not pending:
            break
        before = h.getObjectiveValue()
        batch = sorted(pending)[:16]
        for _,src,upper,a,b in batch:
            cuts.append([[ids[i] for i in src],[js[j] for j in upper]])
            ids.append(len(rows))
            rows.append(({js[j]:c for j,c in a.items()},b))
            local.append((a,b))
        ps.add_rows(h,((a,-highspy.kHighsInf,b) for _,_,_,a,b in batch))
        ps.require(h.run())
        if h.getModelStatus()!=highspy.HighsModelStatus.kOptimal:
            raise ValueError("unfinished local separation")
        record(dict(event="separation",step=step,first_column=js[0],before=before,
                    after=h.getObjectiveValue(),cuts=cuts[-len(batch):]))


def propose(raw, warm, seed, passes, record, *, local_rounds=0, refinements=0, hold_prices=False,
            checkpoint=None):
    import highspy
    if type(local_rounds) is not int or local_rounds<0:
        raise ValueError("expected nonnegative local round count")
    if type(refinements) is not int or refinements<0 or (refinements and not local_rounds):
        raise ValueError("repricing requires positive local rounds")
    if hold_prices and not refinements:
        raise ValueError("fixed-price control requires refinement epochs")
    data, rows, base, eq, cuts = split_search.prepare(raw, warm)
    kinds, terms, rhs, bounds = data
    obj, = [r for r in kinds if kinds[r] == "N"]
    links, _ = block_neighborhood.decompose(data)
    parts = block_neighborhood.components(data, set(links))
    owner = {j:i for i,js in enumerate(parts) for j in js}
    local = [[] for _ in parts]
    shared = []
    for i,(a,_) in enumerate(rows):
        ids = {owner[j] for j in a}
        if len(ids) == 1:
            local[ids.pop()].append(i)
        elif i in eq:
            shared.append(i)
        else:
            raise ValueError("nonlocal inequality requires a separate price")
    doc = json.loads(warm)
    w = dict(doc["weights"])
    families = defaultdict(list)
    for i in shared:
        families[w.get(i,0)].append(i)
    prices = {i:round(Fraction(w.get(i,0),doc["scale"])) for i in shared}
    record(dict(event="structure",links=links,components=parts,shared=shared))
    solvers = []
    for js,ids in zip(parts,local,strict=True):
        index = {j:p for p,j in enumerate(js)}
        problem = ({obj:"N",**{r:"E" if r in eq else "L" for r in ids}},
                   {obj:{},**{r:{index[j]:a for j,a in rows[r][0].items()} for r in ids}},
                   {r:rows[r][1] for r in ids}, [bounds[j] for j in js])
        h,_,_ = ps.build(problem,seed,False)
        solvers.append(h)

    def evaluate(pi):
        costs = [terms[obj].get(j,0) for j in range(len(bounds))]
        offset = -rhs.get(obj,0)
        for i,v in pi.items():
            a,b = rows[i]
            offset -= v*b
            for j,c in a.items():
                costs[j] += v*c
        values = []
        for h,js in zip(solvers,parts,strict=True):
            ps.require(h.changeColsCost(len(js),list(range(len(js))),[costs[j] for j in js]))
            ps.require(h.run())
            if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
                raise ValueError("unfinished local LP")
            values.append(h.getObjectiveValue())
        score = offset+sum(ceil(v-1e-6) for v in values), offset+sum(values)
        record(dict(event="trial",prices=list(pi.items()),offset=offset,values=values,rank=score))
        return score,costs

    rng = Random(seed)
    def walk(pi, directions, count, *, fixed=False):
        best,_ = evaluate(pi)
        for _ in range(count):
            order = list(directions)
            rng.shuffle(order)
            for indices in order:
                for step in (1,-1):
                    trial = dict(pi)
                    if not fixed:
                        for i in indices:
                            trial[i] += step
                    rank,_ = evaluate(trial)
                    if rank > best:
                        best,pi = rank,trial
        return pi

    prices = walk(prices,families.values(),passes)
    _,costs = evaluate(prices)
    if local_rounds:
        # Row IDs in the certificate always refer to this one growing pool.
        # Splitting tied multipliers allows a previously coupled decision to move.
        directions = list(families.values())
        for epoch in range(refinements+1):
            if refinements:
                # Snapshot the LP point that actually seeds separation. A
                # degenerate optimum can move even if prices did not change.
                record(dict(event="separation_input",index=epoch,prices=list(prices.items()),
                            blocks=[dict(value=h.getObjectiveValue(),
                                         point=[[j,float(x)] for j,x in zip(js,h.getSolution().col_value,strict=True) if x])
                                    for h,js in zip(solvers,parts,strict=True)]))
            for h,js,ids in zip(solvers,parts,local,strict=True):
                if ids:
                    separate_local(h,js,ids,rows,bounds,cuts,seed+epoch*local_rounds,
                                   local_rounds,record)
            rank,costs = evaluate(prices)
            if not refinements:
                break
            record(dict(event="epoch",index=epoch,rank=rank,prices=list(prices.items()),cuts=len(cuts)))
            if checkpoint is not None:
                checkpoint(epoch,rank,certificate(raw,solvers,parts,local,costs,cuts,base,prices))
            if epoch<refinements:
                prices = walk(prices,directions,1,fixed=hold_prices)
                _,costs = evaluate(prices)
                directions = [part for ids in directions for part in
                              (ids[:(len(ids)+1)//2],ids[(len(ids)+1)//2:]) if part]
    return certificate(raw,solvers,parts,local,costs,cuts,base,prices)


def certificate(raw,solvers,parts,local,costs,cuts,base,prices):
    # Coalesce blocks with a common denominator only when their LP optima
    # appear integral. Exact rounding is always repeated by the kernel.
    groups = {}
    for i,(h,js,ids) in enumerate(zip(solvers,parts,local,strict=True)):
        dual = [Fraction(-v).limit_denominator(10000) for v in h.getSolution().row_dual]
        k = lcm(*(v.denominator for v in dual))
        value = h.getObjectiveValue()
        key = (k,None if abs(value-round(value)) < 1e-6 else i)
        g = groups.setdefault(key,dict(scale=k,weights=[],form=[]))
        g["weights"].extend([j,int(v*k)] for j,v in zip(ids,dual,strict=True) if v)
        g["form"].extend([j,costs[j]] for j in js if costs[j])
    groups = [g for g in groups.values() if g["form"] or g["weights"]]
    active = {i for g in groups for i,_ in g["weights"] if i>=base}
    for i in reversed(range(len(cuts))):
        if i+base in active:
            active.update(j for j in cuts[i][0] if j>=base)
    remap = {j:base+i for i,j in enumerate(sorted(active))}
    for g in groups:
        g["weights"] = [[remap.get(i,i),v] for i,v in g["weights"]]
    keep = [[[remap.get(i,i) for i in cuts[j-base][0]],cuts[j-base][1]] for j in sorted(active)]
    return dict(model=packing.digest(raw),cuts=keep,groups=groups,
                prices=[[i,v] for i,v in prices.items() if v])


def main():
    import highspy
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("model","warm","out"):
        p.add_argument(key,type=Path)
    p.add_argument("--seed",type=int,default=17)
    p.add_argument("--passes",type=int,default=0)
    p.add_argument("--local-rounds",type=int,default=0)
    p.add_argument("--refinements",type=int,default=0)
    p.add_argument("--hold-prices",action="store_true",
                   help="repeat the incumbent instead of changing prices in each refinement trial")
    a = p.parse_args()
    raw,warm = packing.read(a.model),a.warm.read_bytes()
    a.out.mkdir(parents=True,exist_ok=False)
    start = perf_counter()
    ps.write(a.out/"settings.json",ps.encoded(dict(scope="guided_proposal",model=packing.digest(raw),
             warm=packing.digest(warm),seed=a.seed,passes=a.passes,local_rounds=a.local_rounds,
             refinements=a.refinements,hold_prices=a.hold_prices,
             generator=packing.digest(Path(__file__).read_bytes().replace(b"\r\n",b"\n")),
             threads=1,highs=highspy.Highs().version())))
    with (a.out/"history.jsonl").open("x",encoding="utf8") as f:
        def record(event):
            print(json.dumps(dict(event,seconds=perf_counter()-start)),file=f,flush=True)
        proof = propose(raw,warm,a.seed,a.passes,record,local_rounds=a.local_rounds,
                        refinements=a.refinements,hold_prices=a.hold_prices)
    ps.write(a.out/"proposal.json",(json.dumps(proof,separators=(",",":"))+"\n").encode())


if __name__ == "__main__":
    main()
