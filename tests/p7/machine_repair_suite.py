"""Check feasibility changes across pinned models using the same two programs.

A regression uses the reverse implication: prove that the revised output
violates a row while the original output was feasible. Only a replayed
repair can establish a change. An unchanged screening result is not a proof.
"""
import argparse
from pathlib import Path

from tests.p7 import machine_repair as repair, machine_trial as trial
from tests.p7.machine_review import read, require


def direction(before,after):
    def status(r):
        if r["status"]=="execution_checked":
            return "feasible"
        if r["status"]=="counterexample" and r["exit"].get("reason")=="infeasible_point":
            return "conflict"
        return "unknown"
    pair = status(before),status(after)
    if "unknown" in pair:
        return "unknown"
    if pair[0]==pair[1]:
        return "no_switch_observed"
    return "repair" if pair[0]=="conflict" else "regression"


def check(raw,sources,out):
    out.mkdir(parents=True,exist_ok=False)
    write = trial.write
    write(out/"input.mps",raw)
    screening = []
    for src in sources:
        try:
            screening.append(trial.execute(raw,src)[-1])
        except (trial.Diagnostic,ValueError) as exc:
            screening.append(dict(status="unknown",message=str(exc)[:500]))
    write(out/"screening.json",trial.encoded(screening))
    change = direction(*screening)
    item = dict(model=trial.packing.digest(raw),screening=change,certified=None)
    if change not in ("repair","regression"):
        return item
    failed = int(change=="regression")
    def submission(i):
        return dict(source=sources[i],parts=[],witnesses={})
    req = dict(model=item["model"],contract="optimal",protocol=trial.protocol(),
               submission=submission(failed),parent=None)
    write(out/"request.json",trial.encoded(req))
    first = repair.audit(out,trial.digest(req),submission(1-failed),"upper",out/"initial")
    r = repair.cold(out/"initial",first["request"],out/"cold")
    item.update(request=r["request"],status=r["status"],seconds=first["seconds"]+r["seconds"])
    if r["status"]=="accepted":
        require(r["prior_trace"]==trial.digest(screening[failed]) and
                r["current_trace"]==trial.digest(screening[1-failed]),"changed execution")
        item.update(certified=change,violation=r["violation"],feasible_cost=r["upper"])
    return item


def run(path,pin,models,out):
    req = read(path/"request.json",pin)
    require(req["contract"]=="repair" and req["protocol"]==repair.protocol(),"wrong comparison")
    prior = read(path/"prior"/"request.json",req["parent"])
    require(prior["model"]==req["model"] and prior["protocol"]==trial.protocol()
            and prior["contract"]=="optimal","different parent")
    original = (path/"prior"/"input.mps").read_bytes()
    require(trial.packing.digest(original)==req["model"],"changed input")
    sources = [r["submission"]["source"] for r in (prior,req)]
    inputs = [original]+[p.read_bytes() for p in models]
    hashes = [trial.packing.digest(data) for data in inputs]
    require(len(set(hashes))==len(hashes) and len(inputs)>=2,"expected distinct models")
    out.mkdir(parents=True,exist_ok=False)
    plan = dict(source_request=pin,models=hashes,programs=[trial.packing.digest(s.encode()) for s in sources],
                protocol=repair.protocol(),suite=trial.packing.digest(Path(__file__).read_bytes().replace(b"\r\n",b"\n")))
    trial.write(out/"plan.json",trial.encoded(plan))
    rows = []
    for i,raw in enumerate(inputs):
        item = check(raw,sources,out/str(i))
        rows.append(item)
        print(i,item["screening"],item["certified"],flush=True)
    result = dict(plan=trial.digest(plan),scope="per_model_feasibility_switches",rows=rows,
                  regression_found=any(r["certified"]=="regression" for r in rows),
                  family="open")
    trial.write(out/"result.json",trial.encoded(result))
    return result


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("path",type=Path)
    cli.add_argument("out",type=Path)
    cli.add_argument("models",nargs="+",type=Path)
    cli.add_argument("--expect",required=True)
    args = cli.parse_args()
    run(args.path,args.expect,args.models,args.out)
