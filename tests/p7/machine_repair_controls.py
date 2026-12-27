"""Developer controls only. Repairs are never scored as independent agent work."""
import argparse
from copy import deepcopy
from pathlib import Path

from tests.p7 import machine_repair as repair, machine_capacity as capacity, machine_trial as trial
from tests.p7.machine_controls import study_cases
from tests.p7.machine_review import require, read

# Pinned failed run of the unchanged public scan on a permuted assignment.
COLLISION = "37199631998ea998d21e311000f8f264548de8faa603f6cf333497f119698265"


def controls(collision,out):
    references = {k:ref for k,_,ref in study_cases()}
    for label,raw,old in capacity.faults():
        if label not in ("cover","excess","capacity"):
            continue
        if label=="capacity":
            req = read(collision/"request.json",COLLISION)
            require((collision/"input.mps").read_bytes()==raw,"mismatched collision")
            yield label,collision,COLLISION,dict(req["submission"],source=capacity.SCAN),"optimal"
            continue
        folder = out/label/"parent"
        prior = trial.audit(raw,old,folder)
        require(prior.get("violation",{}).get("status")=="accepted","unproved starting conflict")
        new = references["cover1" if label=="cover" else "choose2"]
        short = dict(new,parts=[],witnesses={})
        yield label,folder,prior["request"],new,"optimal"
        if label=="cover":
            yield "feasible",folder,prior["request"],short,"upper"
            yield "missing",folder,prior["request"],short,"optimal"
            yield "unchanged",folder,prior["request"],old,"upper"
        else:
            bad = deepcopy(new)
            bad["witnesses"]["globalBound"]["numerator"] += 1
            yield "falseBound",folder,prior["request"],bad,"optimal"


def run(collision,out):
    out.mkdir(parents=True,exist_ok=False)
    results = {}
    for label,prior,pin,proposal,kind in controls(collision,out):
        path = out/label
        path.mkdir(exist_ok=True)
        trial.write(path/"proposal.json",trial.encoded(proposal))
        first = repair.audit(prior,pin,proposal,kind,path/"initial")
        replayed = repair.cold(path/"initial",first["request"],path/"cold")
        item = {k:replayed.get(k) for k in ("parent","request","status","lower","upper","first_failure",
                                            "violation","missing","reason","prior_trace","current_trace")}
        item.update(seconds=first["seconds"]+replayed["seconds"],contract=kind)
        results[label] = item
        print(label,item["status"],item["lower"],item["upper"],item["first_failure"],flush=True)
    trial.write(out/"controls.json",trial.encoded(results))
    for label,expected in {"capacity":0,"excess":1,"cover":2,"feasible":None}.items():
        row = results[label]
        require(row["status"]=="accepted" and row["lower"]==expected
                and row["upper"]==(2 if expected is None else expected),"unexpected result: "+label)
    for label in ("falseBound","missing","unchanged"):
        row = results[label]
        require(row["lower"] is None and row["upper"] is None,"unauthorized guarantee")
    require(results["missing"]["first_failure"]=="globalBound" and
            results["unchanged"]["reason"]=="revised point must be feasible","unexpected rejection")
    failure = results["falseBound"]
    log = (out/"falseBound"/"cold"/"audit.log").read_text(encoding="utf8")
    code = (out/"falseBound"/"cold"/"Generated.lean").read_text(encoding="utf8")
    line = code[:code.index("theorem globalBound :")].count("\n")+2
    require(failure["first_failure"]=="kernel" and f"Replay.lean:{line}:" in log and "is false" in log,
            "invalid bound must fail in Lean at the lower bound")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("collision",type=Path)
    parser.add_argument("out",type=Path)
    args = parser.parse_args()
    run(args.collision,args.out)
