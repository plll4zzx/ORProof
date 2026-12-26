"""Propose one complementary integer split. Only packed_split can certify it."""
import argparse
from collections import Counter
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


def estimate(rows, bounds, cost, offset, j, at, sign, side):
    """Rank LP proposals by exact residuals before spending a kernel replay."""
    k,w = side["scale"],side["multiplier"]
    if w < 0:
        raise ValueError("negative split multiplier")
    residual = Counter({i:k*a for i,a in cost.items()})
    residual[j] += sign*w
    numerator = k*offset-w*(at if sign==1 else -at-1)
    for i,v in side["weights"]:
        coeff,b = rows[i]
        numerator -= v*b
        for col,a in coeff.items():
            residual[col] += v*a
    return numerator+sum(min(a*bounds[i][0],a*bounds[i][1]) for i,a in residual.items())


def propose(raw, warm, out, seed=17, seconds=240, *, point=None, linkage=None, jobs=1, candidates=1):
    import highspy
    if (point is None) != (linkage is None) or linkage not in (None,"runtime","stream"):
        raise ValueError("provide both point and linkage for kernel replay")
    if not 1 <= jobs <= 4 or seconds < 1 or candidates < 1:
        raise ValueError("invalid split budget")
    start = perf_counter()
    out.mkdir(parents=True,exist_ok=False)
    model = packing.digest(raw)
    inputs = encoded(dict(model=model,seed=seed,seconds=seconds,threads=1,
          warm=packing.digest(warm) if warm else None,program=packing.digest(Path(__file__).read_bytes()),
          highs=highspy.Highs().version(),linkage=linkage,jobs=jobs,candidates=candidates,
          point=None if point is None else packing.digest(point)))
    write(out/"input.json",inputs)
    cuts = []
    if warm is not None:
        rounding.encode(warm,raw)
        cuts = json.loads(warm)["cuts"]
    data = packing_proposal.parse(raw)
    kinds,terms,rhs,bounds = data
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
    order = sorted(eligible,key=lambda i:(abs(x[i]%1-0.5),-abs(terms[obj].get(i,0)),i))
    index = h.getNumRow()
    k = 10**9
    basis = h.getBasis()
    best = None
    for trial,j in enumerate(order[:candidates]):
        if trial:
            require(h.deleteRows(1,[index]))
            require(h.setBasis(basis))
        if h.getNumRow()!=index:
            raise ValueError("residual local row")
        at = floor(x[j])
        record(trial=trial,column=j,at=at,value=x[j],fractional=len(eligible))
        candidate = dict(model=model,cuts=cuts,column=j,at=at)
        add_rows(h,[({j:1},-inf,at)])
        numerators = []
        for side,sign in (("left",1),("right",-1)):
            if sign < 0:
                require(h.changeRowBounds(index,at+1,inf))
            sol = solve(side)
            dual = sol.row_dual
            weights = [[i,round(-k*v*(signs[i] if i<base else 1))]
                       for i,v in enumerate(dual[:-1]) if round(k*v)]
            candidate[side] = dict(scale=k,weights=weights,multiplier=round(-k*sign*dual[index]))
            numerators.append(estimate(rows,bounds,terms[obj],-rhs.get(obj,0),j,at,sign,candidate[side]))
        close_dependencies(candidate,base)
        proposal = encoded(candidate)
        write(out/f"candidate{trial}.json",proposal)
        score = min(numerators)
        record(trial=trial,numerators=numerators,scale=k,proposed_lower=-(-score//k),
               certificate=packing.digest(proposal))
        if best is None or score > best:
            best,doc,selected = score,candidate,trial
    cert = encoded(doc)
    write(out/"split.json",cert)
    record(certificate=packing.digest(cert),cuts=len(doc["cuts"]),selected=selected,status="proposal")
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
                report["certificate"] != packing.digest(cert) or report["lower"] != -(-best//k)):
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
    p.add_argument("--candidates",type=int,default=1)
    p.add_argument("--point",type=Path)
    p.add_argument("--kernel",choices=("runtime","stream"))
    p.add_argument("--jobs",type=int,choices=range(1,5),default=1)
    a = p.parse_args()
    propose(packing.read(a.model),a.warm.read_bytes() if a.warm else None,a.out,a.seed,a.seconds,
            point=packing.read(a.point) if a.point else None,linkage=a.kernel,jobs=a.jobs,
            candidates=a.candidates)
