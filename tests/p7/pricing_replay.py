"""Generate and cold-compile independent integer lower bounds on linear forms."""
import argparse
import json
from pathlib import Path
from time import perf_counter

from orproof import blocks, frame, half_frame, packed, packed_split, packing, rounding
from tests.p7.price_obligations import fields, pairs


def plan(raw, point, certificate, batch=96, size=384):
    doc = json.loads(certificate,object_pairs_hook=packing.unique)
    fields(doc,["model","cuts","prices","groups"])
    cuts = dict(model=doc["model"],cuts=doc["cuts"],weights=[],scale=1)
    rounding.encode(json.dumps(cuts).encode(),raw)
    data = half_frame.decode(raw,cuts)
    rows,positions,eq,bounds,_,_,parents = data
    prices = pairs(doc["prices"])
    if len(dict(prices)) != len(prices) or any(i not in eq or not 0 < abs(v) < 2**64 for i,v in prices):
        raise ValueError("expected distinct priced equalities")
    if type(doc["groups"]) is not list or not doc["groups"]:
        raise ValueError("missing local bounds")
    empty = dict(model_sha256=doc["model"],weights={},scale=1,triangles=[])
    model = blocks.normalize(raw,point,json.dumps(empty).encode())
    x,original,cost,_,_,_,u,columns,_ = model
    # Keep only the primal tree and the independently proved nested cuts.
    cuts["weights"] = [[i,1] for i in range(len(positions),len(rows))]
    base,d,_,count,_,_ = half_frame.obligations(raw,point,json.dumps(cuts).encode(),batch,size)
    stage,ns,body,deps = base[0][0]
    body += "\n"+(packed.LIB/"SparseDivide.lean").read_text(encoding="utf8")
    waves = [[(stage,["ORProof.Half.divide"]+ns,body,deps)],
             [node for node in base[1] if node[0]=="primal"],base[2]]
    waves.extend(w for w in base[3:] if w and w[0][0]=="rounding")
    ancestor = waves[-1][0][1][-1]
    opening = frame.OPEN+"open ORProof.Half\n"
    batches,leaves,claims = [],[],[]
    used = set(parents)

    def sources(label,atoms,refs):
        names = []
        for i in range(0,max(1,len(atoms)),batch):
            name = label+"Rows"+str(i)
            chunk = atoms[i:i+batch]
            value = packed.summary(packed.aggregate(chunk,1))
            literal = ",".join(map(packed.literal,chunk))
            code = opening+f"""theorem {name} : Valid fullTree {value} :=
  sources _ [{literal}] {refs[i:i+batch]} _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
"""
            batches.append(("weighted",[name],frame.compact(code),["fullPoint"]))
            names.append(name)
        return names

    price_ids = [positions[i]+int(v<0) for i,v in prices]
    links = [("row",abs(v),*packed.unit(original[j][1])) for j,(_,v) in zip(price_ids,prices,strict=True)]
    roots = sources("price",links,[[j] for j in price_ids])
    fees = [t for t in packed.projection(model)[0] if t[0]=="fee"]
    total = packed.aggregate(links+fees,1)
    for idx,g in enumerate(doc["groups"]):
        fields(g,["scale","weights","form"])
        form = pairs(g["form"])
        if len(dict(form))!=len(form) or any(j>=len(bounds) or not a for j,a in form):
            raise ValueError("invalid linear form")
        # Use the existing sparse projection with no branch assumption.
        local_cost = [(0,0)]+[(j+1,a) for j,a in form]
        local = x,original,local_cost,1,0,0,u,columns,[]
        proposal = dict(scale=g["scale"],weights=g["weights"],multiplier=0)
        atoms,refs,extra,k,_,combined,z,seen = packed_split.side_model(local,data,proposal,0,0,1)
        used.update(seen)
        label = f"block{idx}"
        names = sources(label,atoms,refs)
        scaled = [f"(ORProof.Half.scale {v} (by decide +kernel) cut{i})" for i,v in extra]
        proof = blocks.tree(names+scaled,"ORProof.Half.add")
        target = ({j:-a for j,a in form},-z)
        p,q,_ = half_frame.summary(target,k)
        slack = packed.slack(packed.add(combined[0],q),packed.add(combined[1],p))
        face = half_frame.summary(target)
        total = packed.combine(total,face)
        code = opening+f"""theorem {label} : Valid fullTree {packed.summary(face)} :=
  ORProof.Half.divide _ {k} {packed.show(slack)} {proof}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
        leaves.append(("round",[label],frame.compact(code),names+[ancestor]))
        claims.append(dict(name=label,scale=k,numerator=combined[2],lower=z))
        roots.append(label)
    if any(i not in used for i in range(len(positions),len(rows))):
        raise ValueError("unused cut")
    waves.extend([batches,leaves])
    n,off = d["n"],d["offset"]
    z = off+total[2]
    mask = packed.mask(i for i,v in enumerate(x) if i and v)
    hits = [frame.witness(mask,p,q) for _,_,p,q in fees]
    root = opening+f"""def chargesList : List Term := [{','.join(map(packed.literal,fees))}]
theorem fullInterval : Interval fullTree {n} chosen chargesList ({off}) ({z}) ({u}) :=
  ORProof.Half.interval _ {hits} fullPoint
    (traceOK _ chargesList {[[] for _ in fees]} (by decide +kernel)) rfl (by decide +kernel)
    (batch 1 chargesList {packed.summary(packed.aggregate(fees,1))} (by decide +kernel) (by decide +kernel))
    {blocks.tree(roots,"ORProof.Half.add")} [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
open ORProof.SparseBytes
theorem originalInterval (m : Model)
    (ok : aligned m fullTree {n} {d["base"]} chargesList ({off})) :
    Result m (answer chosen {n}) ({z}) ({u}) := restore fullInterval ok
"""
    waves.append([("root",["fullInterval","originalInterval"],frame.compact(root),roots)])
    return waves,d,columns,count,z,u,claims


def replay(raw,point,certificate,out,jobs=1):
    start = perf_counter()
    waves,d,cols,count,z,u,claims = plan(raw,point,certificate)
    frame.stream_library(waves)
    graph,version,driver = packed.audit(raw,out,jobs,waves,frame.runtime(d,cols))
    result = dict(model=packing.digest(raw),point=packing.digest(point),certificate=packing.digest(certificate),
                  status="normalized_bounds",linkage="runtime",original_model_kernel_proof="open",
                  lower=z,upper=u,gap=u-z,groups=claims,columns=len(cols),rows=count,
                  toolchain=version,modules=graph,driver=driver,seconds=perf_counter()-start)
    (out/"report.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("model","point","certificate","out"):
        p.add_argument(key,type=Path)
    p.add_argument("--jobs",type=int,default=1)
    a = p.parse_args()
    result = replay(packing.read(a.model),packing.read(a.point),a.certificate.read_bytes(),a.out,a.jobs)
    print(json.dumps({k:v for k,v in result.items() if k!="modules"}))
