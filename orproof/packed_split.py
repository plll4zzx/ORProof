"""Two complementary LP leaves on one signed-unit frame, with shared global cuts."""
import argparse
from collections import Counter
import json
from pathlib import Path
from time import perf_counter

from orproof import blocks, frame, half_frame, packed, packing, rounding


def side_model(model, data, side, column, at, direction):
    x, original, cost, _, _, _, u, columns, _ = model
    rows, positions, equality, bounds, offset, simple, _ = data
    if type(side) is not dict or set(side) != {"scale","weights","multiplier"}:
        raise ValueError("expected one leaf with separately scoped multipliers")
    k, w = map(packing.integer, (side["scale"],side["multiplier"]))
    if not 0 < k < 2**64 or not 0 <= w < 2**64 or type(side["weights"]) is not list:
        raise ValueError("invalid scale or branch weight")
    residual = Counter({j-1:k*a for j,a in cost if j})
    residual[column] += direction*w
    weights = [0]*len(original)
    cuts, extra, used = [], [], set()
    for pair in side["weights"]:
        if type(pair) is not list or len(pair) != 2:
            raise ValueError("expected row and weight")
        i,v = map(packing.integer,pair)
        if (not 0 <= i < len(rows) or i in used or not 0 < abs(v) < 2**64 or
                v < 0 and i not in equality):
            raise ValueError("invalid leaf weight")
        used.add(i)
        for j,a in rows[i][0].items():
            residual[j] += v*a
        if i < len(positions):
            weights[positions[i]+int(v<0)] = abs(v)
        elif i in simple:
            cuts.append(([(positions[j],1) for j in simple[i]], [j+1 for j in rows[i][0]], v))
        else:
            extra.append((i,v))
    for j in range(len(bounds)):
        a = residual[j]
        weights[offset+2*j:offset+2*j+2] = [max(a,0),max(-a,0)]
    actual = x,[(v,r) for v,(_,r) in zip(weights,original,strict=True)],cost,k,0,0,u,columns,cuts
    terms, d = packed.projection(actual)
    atoms = [t for t in terms if t[0] != "fee"]
    global_sum = packed.aggregate(atoms,1)
    for i,v in extra:
        global_sum = packed.combine(global_sum,half_frame.summary(rows[i],v))
    half = ({column:direction},at if direction == 1 else -at-1)
    combined = packed.combine(global_sum,half_frame.summary(half,w))
    z = -(-combined[2]//k)+d["offset"]
    return atoms,d["refs"][:len(atoms)],extra,k,w,combined,z,used


def plan(raw, point, certificate, batch=96, size=384):
    doc = json.loads(certificate,object_pairs_hook=packing.unique)
    if type(doc) is not dict or set(doc) != {"model","cuts","column","at","left","right"}:
        raise ValueError("both complementary leaves required")
    cuts = dict(model=doc["model"],cuts=doc["cuts"],weights=[],scale=1)
    rounding.encode(json.dumps(cuts).encode(),raw)
    data = half_frame.decode(raw,cuts)
    rows,positions,_,bounds,_,_,parents = data
    j,at = map(packing.integer,(doc["column"],doc["at"]))
    if not 0 <= j < len(bounds) or not bounds[j][0] <= at < bounds[j][1]:
        raise ValueError("split outside variable domain")
    empty = dict(model_sha256=doc["model"],weights={},scale=1,triangles=[])
    model = blocks.normalize(raw,point,json.dumps(empty).encode())
    sides = [side_model(model,data,doc[key],j,at,direction)
             for key,direction in (("left",1),("right",-1))]
    used = parents | sides[0][-1] | sides[1][-1]
    if any(i not in used for i in range(len(positions),len(rows))):
        raise ValueError("unused global cut")
    # Request the common primal tree and all the global cut declarations.
    # Discard the auxiliary dual and its root. Neither leaf may assume the other.
    cuts["weights"] = [[i,1] for i in range(len(positions),len(rows))]
    base,d,columns,count,_,u = half_frame.obligations(raw,point,json.dumps(cuts).encode(),batch,size)
    stage,ns,body,deps = base[0][0]
    body += "\n"+(packed.LIB/"SparseSplit.lean").read_text(encoding="utf8")
    lib = stage,["ORProof.Split.leaf","ORProof.Split.cover"]+ns,body,deps
    waves = [[lib],[node for node in base[1] if node[0]=="primal"],base[2]]
    waves.extend(wave for wave in base[3:] if wave and wave[0][0]=="rounding")
    ancestor = waves[-1][0][1][-1]
    n,off = d["n"],d["offset"]
    z = min(side[6] for side in sides)
    target = ({i-1:-a for i,a in model[2] if i},off-z)
    guard = half_frame.summary(({j:1},at))
    open_ = frame.OPEN+"open ORProof.Half ORProof.Split\n"
    definitions = f"""
def guardRow : ORProof.Packed.Sum := {packed.summary(guard)}
def wanted : ORProof.Packed.Sum := {packed.summary(half_frame.summary(target))}
"""
    stage,names,body,deps = waves[2][0]
    waves[2][0] = stage,names,body+frame.compact(definitions),deps
    batches, leaves = [], []
    for label,h,side in zip(("left","right"),("guardRow","(other guardRow)"),sides,strict=True):
        atoms,refs,extra,k,w,combined,_,_ = side
        names = []
        for i in range(0,max(1,len(atoms)),batch):
            name = label+"Rows"+str(i)
            chunk = atoms[i:i+batch]
            value = packed.summary(packed.aggregate(chunk,1))
            literal = ",".join(map(packed.literal,chunk))
            code = open_+f"""theorem {name} : Valid fullTree {value} :=
  sources _ [{literal}] {refs[i:i+batch]} _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
"""
            batches.append(("weighted",[name],frame.compact(code),["fullPoint"]))
            names.append(name)
        scaled = [f"(ORProof.Half.scale {v} (by decide +kernel) cut{i})" for i,v in extra]
        source = blocks.tree(names+scaled,"ORProof.Half.add")
        p,q,_ = half_frame.summary(target,k)
        slack = packed.slack(packed.add(combined[0],q),packed.add(combined[1],p))
        code = open_+f"""theorem {label}Leaf : Side fullTree {h} wanted :=
  ORProof.Split.leaf _ _ {k} {w} {packed.show(slack)} {source}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
        leaves.append(("leaf",[label+"Leaf"],frame.compact(code),names+[ancestor]))
    waves.extend([batches,leaves])
    fees = [t for t in packed.projection(model)[0] if t[0]=="fee"]
    mask = packed.mask(i for i,v in enumerate(model[0]) if i and v)
    hits = [frame.witness(mask,p,q) for _,_,p,q in fees]
    root = open_+f"""def chargesList : List Term := [{','.join(map(packed.literal,fees))}]
theorem splitCut : Valid fullTree wanted := ORProof.Split.cover leftLeaf rightLeaf
theorem fullInterval : Interval fullTree {n} chosen chargesList ({off}) ({z}) ({u}) :=
  ORProof.Half.interval _ {hits} fullPoint
    (traceOK _ chargesList {[[] for _ in fees]} (by decide +kernel)) rfl (by decide +kernel)
    (batch 1 chargesList {packed.summary(packed.aggregate(fees,1))} (by decide +kernel) (by decide +kernel))
    splitCut [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
open ORProof.SparseBytes
theorem originalInterval (m : Model)
    (ok : aligned m fullTree {n} {d["base"]} chargesList ({off})) :
    Result m (answer chosen {n}) ({z}) ({u}) := restore fullInterval ok
"""
    waves.append([("root",["splitCut","fullInterval","originalInterval"],frame.compact(root),
                   ["leftLeaf","rightLeaf"])])
    return waves,d,columns,count,[v[6] for v in sides],u


def replay(raw, point, certificate, out, jobs=1, mode="stream"):
    if mode not in ("stream","runtime"):
        raise ValueError("unknown linkage")
    start = perf_counter()
    waves,d,cols,count,bounds,u = plan(raw,point,certificate)
    z = min(bounds)
    frame.stream_library(waves)
    if mode == "stream":
        frame.staged(waves,raw,d,cols,count,z,u,stream=True)
    link = frame.runtime(d,cols) if mode=="runtime" else None
    graph,version,driver = packed.audit(raw,out,jobs,waves,link)
    strength = "optimal" if z==u else "bounds"
    result = dict(model=packing.digest(raw),point=packing.digest(point),certificate=packing.digest(certificate),
                  status=("kernel_" if mode=="stream" else "normalized_")+strength,
                  original_model_kernel_proof=strength if mode=="stream" else "open",
                  lower=z,upper=u,gap=u-z,leaf_estimates=bounds,toolchain=version,modules=graph,
                  driver=driver,seconds=perf_counter()-start)
    (out/"report.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("model","point","certificate"):
        p.add_argument(name,type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--linkage",choices=("runtime","stream"),default="stream")
    args = p.parse_args()
    doc = replay(packing.read(args.model),packing.read(args.point),args.certificate.read_bytes(),
                 args.out,args.jobs,args.linkage)
    print(json.dumps({k:v for k,v in doc.items() if k!="modules"}))
