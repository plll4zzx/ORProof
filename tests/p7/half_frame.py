"""Generate kernel obligations for nested half cuts on a signed-unit frame."""
import argparse
from collections import Counter
import json
from pathlib import Path
from time import perf_counter

from orproof import blocks, frame, packed, packing, packing_proposal, rounding
from tests.p7.rounding_search import aggregate, derive


def planes(coefficients, sign):
    positive = [(j, sign*a) for j, a in coefficients.items() if sign*a > 0]
    return [sum(1 << j for j, a in positive if a & (1 << bit))
            for bit in range(max((a.bit_length() for _, a in positive), default=0))]


def summary(row, weight=1):
    terms, rhs = row
    c = {j: a*weight for j, a in terms.items()}
    return planes(c, 1), planes(c, -1), -rhs*weight


def decode(raw, doc):
    kinds, terms, rhs, bounds = packing_proposal.parse(raw)
    rows, positions, equality = [], [], set()
    pos = 0
    for r, kind in kinds.items():
        if kind == "N":
            continue
        sign = -1 if kind == "G" else 1
        if kind == "E":
            equality.add(len(rows))
        rows.append(({j: sign*a for j, a in terms[r].items()}, sign*rhs.get(r, 0)))
        positions.append(pos)
        pos += 1 + int(kind == "E")
    base = len(rows)
    simple = {}
    parents = set()
    for ids, up in doc["cuts"]:
        if max(ids) >= len(rows):
            raise ValueError("forward reference")
        parents.update(i for i in ids if i >= base)
        coeff, _ = aggregate(rows, ids)
        if len(up) != len(set(up)) or any(coeff[j] % 2 != 1 for j in up):
            raise ValueError("unused or duplicate adjustment")
        if (len(ids) == 3 and max(ids) < base and not up and
                all(rows[i][1] == 1 and set(rows[i][0].values()) == {1} for i in ids)
                and all(bounds[j][0] == 0 for j in coeff)):
            simple[len(rows)] = ids
        rows.append(derive(rows, ids, set(up), bounds))
    return rows, positions, equality, bounds, pos, simple, parents


def obligations(raw, point, cert, batch=96, size=384):
    rounding.encode(cert, raw)
    doc = json.loads(cert)
    k = doc["scale"]
    empty = json.dumps(dict(model_sha256=doc["model"], scale=1, weights={}, triangles=[])).encode()
    model = blocks.normalize(raw, point, empty)
    x, original, cost, _, _, _, u, columns, _ = model
    rows, positions, equality, bounds, offset, simple, parents = decode(raw, doc)
    base = len(positions)
    weights = [0]*len(original)
    residual = Counter({j-1: k*a for j, a in cost if j})
    cuts = []
    extra = []
    seen = set()
    for i, w in doc["weights"]:
        if i in seen or i >= len(rows) or not w or (w < 0 and i not in equality) or abs(w) >= 2**64:
            raise ValueError("invalid multiplier")
        seen.add(i)
        for j, a in rows[i][0].items():
            residual[j] += w*a
        if i < base:
            weights[positions[i]+int(w < 0)] += abs(w)
        elif i in simple:
            cuts.append(([(positions[j],1) for j in simple[i]], [j+1 for j in rows[i][0]], w))
        else:
            extra.append((i,w))
    if any(i not in parents and i not in seen for i in range(base,len(rows))):
        raise ValueError("orphan cut")
    for j in range(len(bounds)):
        a = residual[j]
        weights[offset+2*j:offset+2*j+2] = [max(a,0),max(-a,0)]
    # The existing planner supplies only the primal tree and its audited cover.
    base_waves, _ = frame.plan(model,batch,size)
    (_, ns, source, deps), = base_waves[0]
    source += "\n"+(packed.LIB/"SparseHalf.lean").read_text(encoding="utf8")
    lib = ("library", ["ORProof.Half.halve","ORProof.Half.scale","ORProof.Half.interval"]+ns, source, deps)
    shards = [item for item in base_waves[1] if item[0]=="primal"]
    waves = [[lib],shards,base_waves[2]]
    actual = (x,[(w,r) for w,(_,r) in zip(weights,original,strict=True)],cost,k,0,0,u,columns,cuts)
    terms, d = packed.projection(actual)
    n, off = d["n"], d["offset"]
    if d["base"] != offset:
        raise ValueError("inconsistent layout")
    total = packed.aggregate(terms,k)
    sums = []
    traces = []
    for i, start in enumerate(range(0,len(terms),batch)):
        body, s = packed.leaf(terms[start:start+batch],k,i)
        sums.append(s)
        shards.append(("dual",[f"h{i}"],frame.compact(body),[ns[-1]]))
    for start in range(0,len(sums),5):
        names, body, deps = [], frame.OPEN, ["fullPoint"]
        for i in range(start,min(start+5,len(sums))):
            refs = d["refs"][i*batch:(i+1)*batch]
            names.append(f"sound{i}")
            deps.append(f"h{i}")
            body += f"theorem sound{i} : Sound fullTree ts{i} := traceOK _ _ {refs} (by decide +kernel)\n"
        traces.append(("sources",names,body,deps))
    waves.append(traces)
    required = parents | {i for i,_ in extra}
    previous = "fullPoint"
    for i in sorted(required):
        ids, up = doc["cuts"][i-base]
        refs = [positions[j] for j in ids if j < base]
        coeff, _ = aggregate(rows,ids)
        for j, a in coeff.items():
            if a % 2 and (j in up or bounds[j][0] != 0):
                refs.append(offset+2*j+int(j in up))
        atoms = [("row",1,*packed.unit(original[j][1])) for j in refs]
        src = packed.aggregate(atoms,1)
        parents_here = [j for j in ids if j >= base]
        for j in parents_here:
            src = packed.combine(src,summary(rows[j]))
        target = summary(rows[i])
        slack = packed.slack(packed.add(src[0],[0]+target[1]), packed.add(src[1],[0]+target[0]))
        source_terms = ",".join(map(packed.literal, atoms))
        proof = blocks.tree([f"fromRows{i}"]+[f"cut{j}" for j in parents_here],"ORProof.Half.add")
        code = frame.OPEN+f"""open ORProof.Half
def face{i} : ORProof.Packed.Sum := {packed.summary(target)}
theorem fromRows{i} : Valid fullTree {packed.summary(packed.aggregate(atoms,1))} :=
  sources _ [{source_terms}] {[[j] for j in refs]} _
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
theorem cut{i} : Valid fullTree face{i} :=
  halve _ {packed.show(slack)} {proof} (by decide +kernel) (by decide +kernel)
"""
        waves.append([("rounding",[f"fromRows{i}",f"cut{i}"],frame.compact(code),[previous])])
        previous = f"cut{i}"
    scaled = []
    for i,w in extra:
        total = packed.combine(total,summary(rows[i],w))
        scaled.append(f"(ORProof.Half.scale {w} (by decide +kernel) cut{i})")
    z = -(-total[2]//k)+off
    slack = packed.slack(total[0],total[1])
    fees = [t for t in terms if t[0]=="fee"]
    mask = packed.mask(j for j,v in enumerate(x) if j and v)
    hits = [frame.witness(mask,p,q) for _,_,p,q in fees]
    ts = blocks.tree([f"ts{i}" for i in range(len(sums))],"List.append")
    sound = blocks.tree([f"sound{i}" for i in range(len(sums))],"traceJoin")
    def merge(a,b):
        if a+1==b:
            return f"h{a}"
        mid = (a+b)//2
        return f"(ORProof.Packed.merge (join _ _) {merge(a,mid)} {merge(mid,b)} rfl)"
    if not scaled:
        scaled.append("(show ORProof.Half.Valid fullTree ⟨[],[],0⟩ from "
                      "ORProof.Half.sources _ [] [] _ rfl rfl rfl rfl)")
    end = frame.OPEN+f"""def selected : List Term := {ts}
def chargesList : List Term := [{','.join(map(packed.literal,fees))}]
theorem fullInterval : Interval fullTree {n} chosen chargesList ({off}) ({z}) ({u}) :=
  ORProof.Half.interval _ {hits} fullPoint {sound} rfl (by decide +kernel)
    {merge(0,len(sums))} {blocks.tree(scaled,"ORProof.Half.add")} {packed.show(slack)}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
open ORProof.SparseBytes
theorem originalInterval (m : Model)
    (ok : aligned m fullTree {n} {offset} chargesList ({off})) :
    Result m (answer chosen {n}) ({z}) ({u}) := restore fullInterval ok
"""
    deps = [item[1][-1] for item in traces]+[previous]
    waves.append([("root",["fullInterval","originalInterval"],frame.compact(end),deps)])
    return waves,d,columns,len(original),z,u


def replay(raw, point, cert, out, jobs=1, mode="runtime"):
    if mode not in ("runtime","stream"):
        raise ValueError("unsupported linkage")
    start = perf_counter()
    waves,d,columns,count,z,u = obligations(raw,point,cert)
    frame.stream_library(waves)
    if mode == "stream":
        frame.staged(waves,raw,d,columns,count,z,u,stream=True)
    graph,version,driver = packed.audit(raw,out,jobs,waves,frame.runtime(d,columns) if mode=="runtime" else None)
    conclusion = "optimal" if z==u else "bounds"
    doc = dict(status=("kernel_" if mode=="stream" else "normalized_")+conclusion,
               linkage=mode,original_model_kernel_proof=conclusion if mode=="stream" else "open",
               model=packing.digest(raw),point=packing.digest(point),certificate=packing.digest(cert),
               columns=len(columns),rows=count,lower=z,upper=u,gap=u-z,cuts=len(json.loads(cert)["cuts"]),
               toolchain=version,modules=graph,driver=driver,seconds=perf_counter()-start)
    (out/"report.json").write_bytes((json.dumps(doc,indent=2)+"\n").encode())
    return doc


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("model","point","certificate"):
        p.add_argument(name,type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--linkage",choices=("runtime","stream"),default="runtime")
    a = p.parse_args()
    result = replay(packing.read(a.model),packing.read(a.point),a.certificate.read_bytes(),a.out,a.jobs,a.linkage)
    print(json.dumps({k:v for k,v in result.items() if k!="modules"}))
