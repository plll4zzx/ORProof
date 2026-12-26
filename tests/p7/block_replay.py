"""Replay exchange decisions from a pinned runtime receipt, then prove the final point."""
import argparse
import json
from math import isfinite
from pathlib import Path
from time import perf_counter

from orproof import frame, half_frame, packed, packing, packing_proposal, rounding, sparse_bytes
from orproof.packing_search import encoded, exact_cost, write
from tests.p7 import block_neighborhood as bn


def read(data):
    return json.loads(data,object_pairs_hook=packing.unique)


def decisions(raw, point, meta, trace, moves=None):
    empty = encoded(dict(model_sha256=packing.digest(raw),weights={},scale=1,triangles=[]))
    names,x,*_ = sparse_bytes.prepare(raw,point,empty)
    data = packing_proposal.parse(raw)
    obj, = [r for r,kind in data[0].items() if kind=="N"]
    links,blocks = bn.decompose(data)
    u = exact_cost(data,x,obj)
    order = bn.groups(data,x,blocks,links,*(packing.integer(meta[k]) for k in ("width","rounds","seed")))
    steps = iter(trace.splitlines())
    elapsed = 0.0

    def take():
        nonlocal elapsed
        line = next(steps,None)
        if not line:
            raise ValueError("incomplete exchange trace")
        event = read(line)
        t = event.pop("seconds",None)
        if type(t) is not float or not isfinite(t) or t<elapsed:
            raise ValueError("invalid step time")
        elapsed = t
        return event

    first = dict(links=links,blocks=blocks,order=order,upper=u,fixed_outside=len(x)-sum(map(len,blocks)))
    if encoded(take())!=encoded(first):
        raise ValueError("wrong decomposition or order")
    for i,group in enumerate(order):
        step = take()
        if encoded(step)==encoded(dict(status="budget exhausted",iteration=i)):
            if elapsed<meta["seconds"]:
                raise ValueError("early budget stop")
            break
        free = sorted(j for b in group for j in blocks[b])
        expected = dict(iteration=i,group=group,free=free,previous=u,incumbent=packing.digest(encoded(x)))
        status = step.pop("status",None)
        changes = step.pop("changes",None)
        value = step.pop("candidate",None)
        budget = step.pop("budget",None)
        if encoded(step)!=encoded(expected):
            raise ValueError("wrong neighborhood or incumbent")
        if status in ("budget exhausted","box excludes local improvement"):
            if changes is not None or value is not None or budget is not None:
                raise ValueError("unexpected local update")
            if status=="budget exhausted":
                if elapsed<meta["seconds"]:
                    raise ValueError("early budget stop")
                break
            if bn.tighten(bn.restrict(data,x,free),obj,u-1) is not None:
                raise ValueError("invalid box exclusion")
            continue
        if (type(status) is not str or not status.startswith("HighsModelStatus.") or
                type(budget) is not float or not 0<budget<=meta["seconds"]):
            raise ValueError("invalid local observation")
        if changes is None and value is None:
            # A solver status is never an infeasibility proof.
            continue
        if (type(changes) is not list or not changes or status=="HighsModelStatus.kInfeasible"
                or packing.integer(value)>=u):
            raise ValueError("invalid improvement")
        local = bn.tighten(bn.restrict(data,x,free),obj,u-1)
        if local is None:
            raise ValueError("no room for improvement")
        pos = {j:k for k,j in enumerate(free)}
        values = [x[j] for j in free]
        last = -1
        for j,v in changes:
            if packing.integer(j) not in pos or j<=last or packing.integer(v)==x[j]:
                raise ValueError("illegal local edit")
            values[pos[j]] = v
            last = j
        old,before = x,u
        x,u = bn.restore(data,obj,x,free,local,values)
        if u!=value:
            raise ValueError("wrong recovered objective")
        if moves is not None:
            moves.append((i,free,old,values,before,u,x))
    if next(steps,None) is not None:
        raise ValueError("trailing neighborhood")
    return (f"=obj= {u}\n"+"".join(f"{n} {v}\n" for n,v in zip(names,x,strict=True))).encode()


def bundle(source, pin, raw, point, cert, moves=None):
    receipt = (source/"runtime.json").read_bytes()
    if packing.digest(receipt)!=pin:
        raise ValueError("wrong runtime receipt")
    runtime = read(receipt)
    inputs = (source/"input.json").read_bytes()
    trace = (source/"trace.jsonl").read_bytes()
    candidate = (source/"point.sol").read_bytes()
    meta = read(inputs)
    if (runtime["input"]!=packing.digest(inputs) or runtime["trace"]!=packing.digest(trace)
            or runtime["candidate_sha256"]!=packing.digest(candidate)
            or runtime["program_correspondence"]!="open" or runtime["original_model_kernel_proof"]!="open"):
        raise ValueError("changed exchange evidence")
    if (meta["program"]!=packing.digest(Path(bn.__file__).read_bytes()) or
            meta["model"]!=packing.digest(raw) or meta["point"]!=packing.digest(point)
            or meta["certificate"]!=packing.digest(cert)):
        raise ValueError("wrong exchange inputs")
    if decisions(raw,point,meta,trace,moves)!=candidate:
        raise ValueError("wrong restored point")
    return candidate,runtime


def exchange_module(moves,n,z,u):
    """Check each accepted edit against the same decoded model as the final interval."""
    source = (packed.LIB/"SparseNeighborhood.lean").read_text(encoding="utf8")
    source += "\nopen ORProof.Neighborhood ORProof.SparseBytes ORProof.Frame\n"
    names = ["ORProof.Neighborhood."+k for k in ("score","feasible","attainable","inverse","exchange")]
    previous = None
    for i,free,old,ys,before,after,new in moves:
        if previous is not None and previous!=old:
            raise ValueError("disconnected exchange history")
        previous = new
        name = f"exchange{i}"
        source += f"""
theorem {name} : ∃ m, decode rawInput = .ok m ∧
    correctMap m.names.length {free} {old} {ys} ∧
    Exchange m {free} (vec {old}) (vec {ys}) ({before}) ({after}) ∧
    ORProof.Neighborhood.values m.names.length (ORProof.Neighborhood.lift (routeOf {free}) (vec {old}) (vec {ys})) = {new} :=
  ⟨decodedModel, mapping, by decide +kernel,
    exchange _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
"""
        names.append(name)
    source += f"""
theorem exchangedFromBytes : ∃ m, decode rawInput = .ok m ∧
    ORProof.Neighborhood.values m.names.length (answer chosen {n}) = {previous} ∧
    Result m (answer chosen {n}) ({z}) ({u}) :=
  ⟨decodedModel, mapping, by decide +kernel, originalInterval _ completeLink⟩
"""
    return "exchange",names+["exchangedFromBytes"],source,["frameFromBytes"]


def prove(raw,candidate,cert,out,jobs,mode,moves):
    if mode!="stream" or not moves:
        return half_frame.replay(raw,candidate,cert,out,jobs,mode)
    start = perf_counter()
    waves,d,columns,count,z,u = half_frame.obligations(raw,candidate,cert)
    frame.stream_library(waves)
    frame.staged(waves,raw,d,columns,count,z,u,stream=True)
    waves.append([exchange_module(moves,d["n"],z,u)])
    graph,version,driver = packed.audit(raw,out,jobs,waves,None)
    strength = "optimal" if z==u else "bounds"
    report = dict(status="kernel_"+strength,original_model_kernel_proof=strength,
                  linkage=mode,model=packing.digest(raw),point=packing.digest(candidate),
                  certificate=packing.digest(cert),columns=len(columns),rows=count,lower=z,upper=u,
                  gap=u-z,exchanges=len(moves),toolchain=version,modules=graph,driver=driver,
                  seconds=perf_counter()-start)
    write(out/"report.json",encoded(report))
    return report


def replay(source, pin, raw, point, cert, out, mode, jobs):
    start = perf_counter()
    moves = []
    candidate,runtime = bundle(source,pin,raw,point,cert,moves)
    out.mkdir(parents=True,exist_ok=False)
    fresh = rounding.check(raw,candidate,cert)
    previous = {k:v for k,v in runtime.items() if k not in ("input","trace","seconds","program_correspondence")}
    if encoded(fresh)!=encoded(previous):
        raise ValueError("different runtime result")
    write(out/"runtime.json",encoded(fresh))
    report = prove(raw,candidate,cert,out/"proof",jobs,mode,moves)
    if (report["model"]!=packing.digest(raw) or report["point"]!=packing.digest(candidate)
            or report["certificate"]!=packing.digest(cert) or report["upper"]!=fresh["upper"]
            or report["lower"]!=fresh["lower"]):
        raise ValueError("inconsistent final proof")
    result = dict(source=pin,checker=packing.digest(Path(__file__).read_bytes()),
                  proof=packing.digest((out/"proof/report.json").read_bytes()),
                  runtime=packing.digest(encoded(fresh)),status=report["status"],
                  kernel_exchanges=report.get("exchanges",0),
                  lower=report["lower"],upper=report["upper"],program_correspondence="open",
                  original_model_kernel_proof=report["original_model_kernel_proof"],
                  seconds=perf_counter()-start)
    write(out/"replay.json",encoded(result))
    return result


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("model","point","certificate","source"):
        p.add_argument(name,type=Path)
    p.add_argument("--expect",required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,choices=range(1,5),default=1)
    p.add_argument("--linkage",choices=("stream","runtime"),default="stream")
    a = p.parse_args()
    print(json.dumps(replay(a.source,a.expect,packing.read(a.model),packing.read(a.point),
                            packing.read(a.certificate),a.out,a.linkage,a.jobs)))
