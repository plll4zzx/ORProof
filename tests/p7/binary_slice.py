"""Solve a runtime-projected binary slice and certify the entire slice in Lean.

The outer MPS, fixing and substitution are not proved by this diagnostic.
Neither a solver status nor this local minimum grants a global bound.
"""
import argparse
from pathlib import Path
from time import perf_counter

from formal import kernel
from orproof import blocks, packing
from tests.p7 import machine_trial as trial
from tests.p7.machine_review import read, require

LIB = trial.ROOT/"library/p7"
LIBS = [LIB/"SparseDual.lean",LIB/"SparseBinarySlice.lean"]
LIMIT = 8


def protocol():
    paths = LIBS+[Path(__file__),Path(blocks.__file__),Path(blocks.sparse_bytes.__file__),
                  Path(blocks.packing_proposal.__file__),Path(packing.__file__)]
    return {f.name:packing.digest(f.read_bytes().replace(b"\r\n",b"\n")) for f in paths}


def project(raw,sol,free):
    require(type(free) is list and 0<len(free)<=LIMIT and all(type(j) is int and j>=0 for j in free)
            and len(set(free))==len(free),"choose distinct zero-based columns within the slice budget")
    first,_,tail = sol.lstrip().partition(b"\n")
    require(len(first.split())==2 and first.split()[0]==b"=obj=","missing point header")
    empty = trial.encoded(dict(model_sha256=packing.digest(raw),scale=1,weights={},triangles=[]))
    x,rows,cost,_,_,_,_,names,_ = blocks.normalize(raw,b"=obj= 0\n"+tail,empty)
    require(max(free)<len(names),"unknown column")
    lookup = {j+1:i+1 for i,j in enumerate(free)}

    def reduce_row(row):
        fixed = 0
        terms = []
        for j,a in row:
            if j not in lookup:
                fixed += a*x[j]
            elif a:
                terms.append((lookup[j],a))
        return fixed,tuple(sorted(terms))
    # Runtime proposal only. Keep the tightest constant per identical linear part.
    maxima = {}
    for i,(_,r) in enumerate(rows):
        fixed,terms = reduce_row(r)
        if terms not in maxima or fixed>maxima[terms][0]:
            maxima[terms] = fixed,i
    base,linear = reduce_row(cost)
    return dict(columns=len(names),expanded_rows=len(rows),free=free,names=[names[j] for j in free],
                previous=[x[j+1] for j in free],objective=[[0,base]]+[list(p) for p in linear],
                retained=[i for _,i in maxima.values()],
                rows=[[[0,b]]+[list(p) for p in terms] for terms,(b,_) in maxima.items()])


def propose(data):
    from scipy.optimize import Bounds, LinearConstraint, milp
    import numpy as np
    n = len(data["free"])
    def dense(row):
        v = [0]*n
        for j,a in row[1:]:
            v[j-1] += a
        return v
    rows = data["rows"]
    constraints = LinearConstraint(np.array([dense(r) for r in rows],dtype=float),
                                   ub=[-r[0][1] for r in rows])
    res = milp(dense(data["objective"]),integrality=np.ones(n),bounds=Bounds(0,1),
               constraints=constraints,options=dict(time_limit=5))
    if res.x is None:
        return dict(status=int(res.status),reason=str(res.message))
    return dict(status=int(res.status),point=[round(float(v)) for v in res.x],
                value=round(float(res.fun))+data["objective"][0][1])


def module(data,candidate):
    n = len(data["free"])
    x,z = candidate["point"],candidate["value"]
    require(type(x) is list and len(x)==n and all(type(v) is int for v in x) and type(z) is int,
            "expected integer proposal")
    def row(r):
        return str([tuple(term) for term in r])
    rows = "["+",".join(map(row,data["rows"]))+"]"
    code = "\n".join(p.read_text(encoding="utf8") for p in LIBS)
    code += f"""
open ORProof.SparseDual ORProof.BinarySlice
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
def slicedRows : List Row := {rows}
def slicedCost : Row := {row(data["objective"])}
theorem checkedSlice : Best {n} slicedRows slicedCost {x} ({z}) :=
  sound (by decide +kernel)
theorem coveredCount : (cube {n}).length = {2**n} := by rw [count]
"""
    names = ["ORProof.BinarySlice."+k for k in ("covers","count","sound","compress")]
    names += ["checkedSlice","coveredCount"]
    return code+"".join("run_cmd ORProof.audit `"+name+"\n" for name in names),names


def slice_id(data):
    """Compare projected systems in the caller's chosen coordinate order."""
    return trial.digest(dict(dimension=len(data["free"]),rows=sorted(data["rows"]),
                             objective=data["objective"]))


def audit(raw,point,free,out,*,replay=None,expect_slice=None):
    start = perf_counter()
    out.mkdir(parents=True,exist_ok=False)
    data = project(raw,point,free)
    identity = slice_id(data)
    require(expect_slice is None or identity==expect_slice,"different projected problem")
    candidate = propose(data) if replay is None else replay["proposal"]
    req = dict(model=packing.digest(raw),fixed=packing.digest(point),free=free,protocol=protocol(),
               projection=trial.digest(data),slice_id=identity,proposal=candidate,
               contract="projected_binary_slice")
    if replay is not None:
        require(trial.encoded(req)==trial.encoded(replay),"different model, fixed point, projection or protocol")
    trial.write(out/"request.json",trial.encoded(req))
    trial.write(out/"slice.json",trial.encoded(data))
    r = dict(request=trial.digest(req),slice_id=identity,status="no_candidate",local_minimum=None,
             projection="runtime",global_bound=None)
    if "point" in candidate:
        src,names = module(data,candidate)
        trial.write(out/"Generated.lean",src.encode())
        status,axioms,log = kernel.audited_module(kernel.ROOT,src,names)
        trial.write(out/"audit.log",log.encode())
        r.update(status=status,axioms=axioms)
        if status=="accepted":
            r.update(local_minimum=candidate["value"],point=candidate["point"],domain_size=2**len(free))
    r["artifacts"] = trial.artifacts(out)
    r["seconds"] = perf_counter()-start
    trial.write(out/"report.json",trial.encoded(r))
    return r


def cold(raw,point,prior,pin,out):
    req = read(prior/"request.json",pin)
    r = audit(raw,point,req["free"],out,replay=req)
    old = read(prior/"report.json")
    require(r["request"]==pin and trial.artifacts(prior)==r["artifacts"] and
            {k:v for k,v in r.items() if k!="seconds"}=={k:v for k,v in old.items() if k!="seconds"},
            "different replay evidence")
    return r


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("model","point","out"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--free",nargs="+",type=int,required=True)
    cli.add_argument("--expect-slice",help="require the same projected rows, dimension and cost")
    args = cli.parse_args()
    kernel.build(kernel.ROOT)
    a = audit(packing.read(args.model),packing.read(args.point),args.free,args.out/"initial",
              expect_slice=args.expect_slice)
    b = cold(packing.read(args.model),packing.read(args.point),args.out/"initial",a["request"],args.out/"cold")
    print(b["request"],b["status"],b["local_minimum"],b["global_bound"],b["slice_id"])
