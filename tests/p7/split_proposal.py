"""Propose one complementary integer split. Only packed_split can certify it."""
import argparse
import json
from math import floor
from pathlib import Path
from time import perf_counter

from orproof import half_frame, packing, packing_proposal, rounding
from orproof.packing_search import add_rows, build, encoded, require, write


def close_dependencies(doc, base):
    """Keep the union of both global dependency closures, in topological order."""
    active = {i for name in ("left","right") for i,_ in doc[name]["weights"]}
    cuts = doc["cuts"]
    for i in reversed(range(len(cuts))):
        if base+i in active:
            active.update(cuts[i][0])
    kept = sorted(i for i in active if i >= base)
    remap = {i:base+j for j,i in enumerate(kept)}
    doc["cuts"] = [[[remap.get(i,i) for i in cuts[j-base][0]],cuts[j-base][1]] for j in kept]
    for name in ("left","right"):
        doc[name]["weights"] = [[remap.get(i,i),v] for i,v in doc[name]["weights"]]


def propose(raw, warm, out, seed=17, seconds=240, *, point=None, linkage=None, jobs=1):
    import highspy
    if (point is None) != (linkage is None) or linkage not in (None,"runtime","stream"):
        raise ValueError("provide both point and linkage for kernel replay")
    if not 1 <= jobs <= 4 or seconds < 1:
        raise ValueError("invalid split budget")
    start = perf_counter()
    out.mkdir(parents=True,exist_ok=False)
    model = packing.digest(raw)
    inputs = encoded(dict(model=model,seed=seed,seconds=seconds,threads=1,
          warm=packing.digest(warm) if warm else None,program=packing.digest(Path(__file__).read_bytes()),
          highs=highspy.Highs().version(),linkage=linkage,jobs=jobs,
          point=None if point is None else packing.digest(point)))
    write(out/"input.json",inputs)
    cuts = []
    if warm is not None:
        rounding.encode(warm,raw)
        cuts = json.loads(warm)["cuts"]
    data = packing_proposal.parse(raw)
    kinds,terms,_,_ = data
    h,names,obj = build(data,seed,False)
    base = len(names)
    signs = [-1 if kinds[name]=="G" else 1 for name in names]
    rows = half_frame.decode(raw,dict(cuts=cuts))[0]
    inf = highspy.kHighsInf
    add_rows(h,((a,-inf,b) for a,b in rows[base:]))
    def record(**event):
        event.update(seconds=perf_counter()-start)
        with (out/"trace.jsonl").open("a",encoding="utf8") as f:
            print(json.dumps(event,allow_nan=False),file=f)
        print(event,flush=True)

    def solve(stage):
        remaining = seconds-(perf_counter()-start)
        if remaining <= 0:
            record(stage=stage,status="budget exhausted")
            raise ValueError("exhausted split budget")
        require(h.setOptionValue("time_limit",remaining))
        h.run()
        status = h.getModelStatus()
        if status != highspy.HighsModelStatus.kOptimal:
            record(stage=stage,status=str(status))
            raise ValueError("missing optimal relaxation")
        record(stage=stage,objective=h.getObjectiveValue(),status=str(status))
        return h.getSolution()

    x = solve("root").col_value
    eligible = [i for i,v in enumerate(x) if abs(v-round(v)) > 1e-6]
    if not eligible:
        raise ValueError("no fractional integer column")
    j = min(eligible,key=lambda i:(abs(x[i]%1-0.5),-abs(terms[obj].get(i,0)),i))
    at = floor(x[j])
    record(column=j,at=at,value=x[j],fractional=len(eligible))
    doc = dict(model=model,cuts=cuts,column=j,at=at)
    index = h.getNumRow()
    add_rows(h,[({j:1},-inf,at)])
    k = 10**9
    for side,sign in (("left",1),("right",-1)):
        if sign < 0:
            require(h.changeRowBounds(index,at+1,inf))
        sol = solve(side)
        weights = [[i,round(-k*v*(signs[i] if i<base else 1))]
                   for i,v in enumerate(sol.row_dual[:-1]) if round(k*v)]
        doc[side] = dict(scale=k,weights=weights,multiplier=round(-k*sign*sol.row_dual[index]))
    close_dependencies(doc,base)
    cert = encoded(doc)
    write(out/"split.json",cert)
    record(certificate=packing.digest(cert),cuts=len(doc["cuts"]),status="proposal")
    if point is not None:
        from tests.p7 import packed_split
        trace = (out/"trace.jsonl").read_bytes()
        report = packed_split.replay(raw,point,cert,out/"proof",jobs,linkage)
        for name,data in (("input.json",inputs),("trace.jsonl",trace),("split.json",cert)):
            if (out/name).read_bytes() != data:
                raise ValueError("changed search evidence: "+name)
        proof = (out/"proof/report.json").read_bytes()
        if (json.loads(proof,object_pairs_hook=packing.unique) != report or
                report["model"] != model or report["point"] != packing.digest(point) or
                report["certificate"] != packing.digest(cert)):
            raise ValueError("mismatched split proof")
        joint = encoded(dict(input=packing.digest(inputs),trace=packing.digest(trace),
                        proof=packing.digest(proof),certificate=packing.digest(cert),
                        checker=packing.digest(Path(packed_split.__file__).read_bytes()),
                        lower=report["lower"],upper=report["upper"],status=report["status"],
                        original_model_kernel_proof=report["original_model_kernel_proof"],
                        program_correspondence="open",seconds=perf_counter()-start))
        write(out/"joint.json",joint)
        print("joint_sha256",packing.digest(joint))
    return cert


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("--warm",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--seconds",type=int,default=240)
    p.add_argument("--seed",type=int,default=17)
    p.add_argument("--point",type=Path)
    p.add_argument("--kernel",choices=("runtime","stream"))
    p.add_argument("--jobs",type=int,choices=range(1,5),default=1)
    a = p.parse_args()
    propose(packing.read(a.model),a.warm.read_bytes() if a.warm else None,a.out,a.seed,a.seconds,
            point=packing.read(a.point) if a.point else None,linkage=a.kernel,jobs=a.jobs)
