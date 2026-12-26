"""Propose one complementary integer split. Only packed_split can certify it."""
import argparse
from collections import Counter
import json
from math import floor, isfinite
from pathlib import Path
from time import perf_counter

from orproof import half_frame, packing, packing_proposal, rounding, rounding_search, packed_split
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


def program():
    """All Python participants and the Lean sources from which the proof is built."""
    pins = rounding_search.program()
    sources = [Path(__file__), Path(packed_split.__file__)]
    names = ("RawMps", "SparseDual", "SparseBytes", "SparsePacked", "SparseBridge",
             "SparseFrame", "SparseStream", "SparseBlocks", "SparseStages", "SparseFrameStages",
             "SparseWindows", "SparseAssembly", "SparseHalf", "SparseSplit", "SparseStreamIO")
    sources += [packing.CHECKER.with_name(name+".lean") for name in names]
    for path in sources:
        pins[path.name] = packing.digest(path.read_bytes().replace(b"\r\n",b"\n"))
    return pins


def prepare(raw, warm):
    cuts = []
    if warm is not None:
        rounding.encode(warm,raw)
        cuts = json.loads(warm)["cuts"]
    data = packing_proposal.parse(raw)
    rows,positions,equality,*_ = half_frame.decode(raw,dict(cuts=cuts))
    return data,rows,len(positions),equality,cuts


def number(v):
    if type(v) is not float or not isfinite(v):
        raise ValueError("expected finite LP observation")
    return v


SCALE = 10**9


def recover(observation, signs, equality, count, sign):
    """Recover exact row weights from a sparse observation in original row order."""
    weights = []
    previous = -1
    for pair in observation["dual"]:
        if type(pair) is not list or len(pair)!=2:
            raise ValueError("invalid dual entry")
        i,v = packing.integer(pair[0]),number(pair[1])
        if not previous < i < count or v == 0:
            raise ValueError("invalid dual row")
        previous = i
        w = round(-SCALE*v*(signs[i] if i < len(signs) else 1))
        if w < 0 and i not in equality or abs(w) >= 2**64:
            raise ValueError("invalid dual sign or weight")
        if w:
            weights.append([i,w])
    multiplier = round(-SCALE*sign*number(observation["local"]))
    if not 0 <= multiplier < 2**64:
        raise ValueError("invalid local dual")
    return dict(scale=SCALE,weights=weights,multiplier=multiplier)


def policy(prepared, model, candidates, observe, emit, save):
    """Deterministic search decisions given untrusted LP observations."""
    (kinds,terms,rhs,bounds),rows,base,equality,cuts = prepared
    obj, = [name for name,kind in kinds.items() if kind=="N"]
    cost = terms[obj]
    signs = [-1 if kind=="G" else 1 for kind in kinds.values() if kind!="N"]
    root = observe(dict(stage="root"))
    x = root["values"]
    if type(x) is not list or len(x)!=len(bounds):
        raise ValueError("wrong root vector length")
    eligible = [i for i,v in enumerate(x) if abs(number(v)-round(v)) > 1e-6]
    if not eligible:
        raise ValueError("no fractional integer column")
    order = sorted(eligible,key=lambda i:(abs(x[i]%1-0.5),-abs(cost.get(i,0)),i))
    best = None
    for trial,j in enumerate(order[:candidates]):
        at = floor(x[j])
        if not bounds[j][0] <= at < bounds[j][1]:
            raise ValueError("split outside variable domain")
        emit(dict(trial=trial,column=j,at=at,value=x[j],fractional=len(eligible)))
        candidate = dict(model=model,cuts=cuts,column=j,at=at)
        numerators = []
        for side,sign in (("left",1),("right",-1)):
            action = dict(stage=side,trial=trial,column=j,at=at)
            leaf = recover(observe(action),signs,equality,len(rows),sign)
            candidate[side] = leaf
            numerators.append(estimate(rows,bounds,cost,-rhs.get(obj,0),j,at,sign,leaf))
        close_dependencies(candidate,base)
        proposal = encoded(candidate)
        save(trial,proposal)
        score = min(numerators)
        emit(dict(trial=trial,numerators=numerators,scale=SCALE,proposed_lower=-(-score//SCALE),
                  certificate=packing.digest(proposal)))
        if best is None or score > best:
            best,cert,selected,count = score,proposal,trial,len(candidate["cuts"])
    emit(dict(certificate=packing.digest(cert),cuts=count,selected=selected,status="proposal"))
    return cert, -(-best//SCALE), selected


def search(prepared, model, seed, candidates, seconds, out, start):
    import highspy
    data,rows,base,_,_ = prepared
    h,names,_ = build(data,seed,False)
    inf = highspy.kHighsInf
    add_rows(h,((a,-inf,b) for a,b in rows[base:]))
    index = len(rows)
    basis = None

    def record(event):
        event = dict(event,seconds=perf_counter()-start)
        with (out/"trace.jsonl").open("a",encoding="utf8") as f:
            print(json.dumps(event,allow_nan=False),file=f)
        print({k:v for k,v in event.items() if k!="observation"},flush=True)

    def solve(action):
        nonlocal basis
        stage = action["stage"]
        if stage=="left":
            if action["trial"]:
                require(h.deleteRows(1,[index]))
                require(h.setBasis(basis))
            if h.getNumRow()!=index:
                raise ValueError("residual local row")
            add_rows(h,[({action["column"]:1},-inf,action["at"])])
        elif stage=="right":
            require(h.changeRowBounds(index,action["at"]+1,inf))
        remaining = seconds-(perf_counter()-start)
        if remaining <= 0:
            record(dict(action,status="budget exhausted"))
            raise ValueError("exhausted split budget")
        require(h.setOptionValue("time_limit",remaining))
        h.run()
        status = h.getModelStatus()
        if status != highspy.HighsModelStatus.kOptimal:
            record(dict(action,status=str(status)))
            raise ValueError("missing optimal relaxation")
        sol = h.getSolution()
        if stage=="root":
            basis = h.getBasis()
            observation = dict(values=sol.col_value)
        else:
            dual = sol.row_dual
            if len(dual)!=index+1:
                raise ValueError("unexpected local row")
            observation = dict(dual=[[i,v] for i,v in enumerate(dual[:-1]) if v],local=dual[index])
        record(dict(action,objective=h.getObjectiveValue(),status=str(status),observation=observation))
        return observation

    def save(trial,proposal):
        write(out/f"candidate{trial}.json",proposal)

    return policy(prepared,model,candidates,solve,record,save)


def verify_trace(source, trace, prepared, model, candidates):
    """Consume exactly the actions regenerated from observations. No solver is loaded."""
    events = iter(trace.splitlines())
    elapsed = 0.0

    def take():
        nonlocal elapsed
        line = next(events,None)
        if not line:
            raise ValueError("incomplete search trace")
        event = rounding_search.read_json(line)
        if type(event) is not dict or number(event.get("seconds")) < elapsed:
            raise ValueError("invalid trace time")
        elapsed = event.pop("seconds")
        return event

    def check(event, expected):
        if encoded(event)!=encoded(expected):
            raise ValueError("search action mismatch")

    def observe(action):
        event = take()
        obs = event.pop("observation",None)
        fields = {"values"} if action["stage"]=="root" else {"dual","local"}
        if type(obs) is not dict or set(obs)!=fields:
            raise ValueError("missing LP observation")
        number(event.pop("objective",None))
        check(event,dict(action,status="HighsModelStatus.kOptimal"))
        return obs

    def save(trial,proposal):
        if (source/f"candidate{trial}.json").read_bytes()!=proposal:
            raise ValueError(f"changed proposal {trial}")

    result = policy(prepared,model,candidates,observe,lambda event:check(take(),event),save)
    if next(events,None) is not None:
        raise ValueError("trailing search action")
    return result


def claims(report):
    return {key:report[key] for key in ("lower","upper","status","original_model_kernel_proof")}


def propose(raw, warm, out, seed=17, seconds=240, *, point=None, linkage=None, jobs=1, candidates=1):
    import highspy
    if (point is None)!=(linkage is None) or linkage not in (None,"runtime","stream"):
        raise ValueError("provide both point and linkage for kernel replay")
    if not 1 <= jobs <= 4 or seconds < 1 or candidates < 1:
        raise ValueError("invalid split budget")
    start = perf_counter()
    out.mkdir(parents=True,exist_ok=False)
    model = packing.digest(raw)
    pins = program()
    inputs = encoded(dict(model=model,seed=seed,seconds=seconds,threads=1,
          warm=packing.digest(warm) if warm is not None else None,program=pins,
          highs=highspy.Highs().version(),linkage=linkage,jobs=jobs,candidates=candidates,
          point=None if point is None else packing.digest(point)))
    write(out/"input.json",inputs)
    prepared = prepare(raw,warm)
    result = search(prepared,model,seed,candidates,seconds,out,start)
    cert,lower,selected = result
    write(out/"split.json",cert)
    if point is None:
        return cert
    trace = (out/"trace.jsonl").read_bytes()
    if verify_trace(out,trace,prepared,model,candidates)!=result:
        raise ValueError("split decision mismatch")
    del prepared
    report = packed_split.replay(raw,point,cert,out/"proof",jobs,linkage)
    for name,data in (("input.json",inputs),("trace.jsonl",trace),("split.json",cert)):
        if (out/name).read_bytes()!=data:
            raise ValueError("changed search evidence: "+name)
    proof = (out/"proof/report.json").read_bytes()
    if (rounding_search.read_json(proof)!=report or report["model"]!=model or
            report["point"]!=packing.digest(point) or report["certificate"]!=packing.digest(cert)
            or report["lower"]!=lower or program()!=pins):
        raise ValueError("mismatched split proof")
    joint = encoded(dict(input=packing.digest(inputs),trace=packing.digest(trace),
                    proof=packing.digest(proof),certificate=packing.digest(cert),selected=selected,
                    **claims(report),program_correspondence="open",seconds=perf_counter()-start))
    write(out/"joint.json",joint)
    print("joint_sha256",packing.digest(joint))
    return cert


def bundle(source, expected, raw, point, warm):
    """Read data only, bound to an external receipt and the local implementation."""
    receipt = (source/"joint.json").read_bytes()
    if packing.digest(receipt)!=expected:
        raise ValueError("wrong joint receipt")
    joint = rounding_search.read_json(receipt)
    fields = {"input","trace","proof","certificate","selected","lower","upper","status",
              "original_model_kernel_proof","program_correspondence","seconds"}
    if set(joint)!=fields or joint["program_correspondence"]!="open":
        raise ValueError("unsupported split claim")

    def bound(name,path):
        data = (source/path).read_bytes()
        if packing.digest(data)!=joint[name]:
            raise ValueError("changed "+name)
        return data

    meta = rounding_search.read_json(bound("input","input.json"))
    if meta["program"]!=program():
        raise ValueError("program revision mismatch")
    if (meta["model"]!=packing.digest(raw) or meta["point"]!=packing.digest(point) or
            meta["warm"]!=(packing.digest(warm) if warm is not None else None)):
        raise ValueError("wrong model, point or warm cuts")
    mode = meta["linkage"]
    count = packing.integer(meta["candidates"])
    if (mode not in ("stream","runtime") or count<1 or packing.integer(meta["threads"])!=1
            or packing.integer(meta["seconds"])<1 or not 1<=packing.integer(meta["jobs"])<=4):
        raise ValueError("invalid split configuration")
    trace = bound("trace","trace.jsonl")
    cert = bound("certificate","split.json")
    proof = rounding_search.read_json(bound("proof","proof/report.json"))
    if (encoded(claims(joint))!=encoded(claims(proof)) or proof["model"]!=meta["model"] or
            proof["point"]!=meta["point"] or proof["certificate"]!=joint["certificate"]):
        raise ValueError("conflicting split claim")
    candidate,lower,selected = verify_trace(source,trace,prepare(raw,warm),meta["model"],count)
    if (candidate!=cert or lower!=packing.integer(joint["lower"]) or
            selected!=packing.integer(joint["selected"])):
        raise ValueError("wrong split selection")
    return mode,cert,selected,proof


def replay(source, expected, raw, point, warm, out, jobs=1):
    start = perf_counter()
    mode,cert,selected,proof = bundle(source,expected,raw,point,warm)
    out.mkdir(parents=True,exist_ok=False)
    report = packed_split.replay(raw,point,cert,out/"proof",jobs,mode)
    if rounding_search.semantics(report)!=rounding_search.semantics(proof):
        raise ValueError("kernel replay mismatch")
    receipt = dict(source=expected,proof=packing.digest((out/"proof/report.json").read_bytes()),
                   certificate=packing.digest(cert),selected=selected,**claims(report),
                   search_decisions="replayed_from_observations",program_correspondence="open",
                   seconds=perf_counter()-start)
    write(out/"replay.json",encoded(receipt))
    return receipt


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
    p.add_argument("--replay",type=Path,help="cold rebuild from pinned LP observations without HiGHS")
    p.add_argument("--expect",help="externally recorded SHA-256 of joint.json")
    a = p.parse_args()
    if (a.replay is None)!=(a.expect is None) or (a.replay and (a.kernel or not a.point)):
        p.error("use --replay and --expect with --point, linkage is fixed by the receipt")
    raw = packing.read(a.model)
    warm = a.warm.read_bytes() if a.warm else None
    point = packing.read(a.point) if a.point else None
    if a.replay:
        print(json.dumps(replay(a.replay,a.expect,raw,point,warm,a.out,a.jobs)))
    else:
        propose(raw,warm,a.out,a.seed,a.seconds,point=point,linkage=a.kernel,
                jobs=a.jobs,candidates=a.candidates)
