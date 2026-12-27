"""Replay the same submitted program over a frozen panel of public MPS inputs.

A feasible cost describes this particular execution. A conflict refutes only
the returned point. Unknown, late or unproved results cannot win comparisons.
"""
import argparse
import math
from pathlib import Path
import re
from time import perf_counter

from tests.p7 import machine_trial as trial
from tests.p7.machine_review import read, require


def validate(root,pin,arm):
    doc = read(root/"plan.json",pin)
    require(doc["schema"]=="public-repair-pair-1" and doc["protocol"]==trial.protocol()
            and doc["scope"]=="public_exploratory" and doc["resource_usage"]=="not_attested"
            and doc["isolation"]=="context_only","unexpected plan or scope")
    require(arm in ("single","paired") and arm in doc["prompts"],"unknown condition")
    receipt = read(root/(arm+"-receipt.json"))
    elapsed = receipt["elapsed"]
    require(type(elapsed) in (int,float) and math.isfinite(elapsed) and 0<=elapsed<=900,
            "outside declared dispatch window")
    prompt = (root/(arm+".txt")).read_bytes()
    require(receipt["plan"]==pin and receipt["prompt"]==doc["prompts"][arm]==trial.packing.digest(prompt)
            and type(receipt["agent"]) is str and receipt["agent"].strip(),"different delivery")
    entry = read(root/(arm+".json"),receipt["response"])
    trial.po.fields(entry,["source","rationale"])
    require(all(type(x) is str and x.strip() for x in entry.values()),"missing program or rationale")
    models = {}
    for k,h in doc["models"].items():
        require(re.fullmatch("[a-zA-Z0-9_-]+",k),"invalid label")
        raw = (root/(k+".mps")).read_bytes()
        require(trial.packing.digest(raw)==h,"different model")
        models[k] = raw
    require(models and len(set(models.values()))==len(models),"empty or duplicate panel")
    return models,entry,receipt


def evidence(r):
    upper = r["upper"]
    if type(upper) is int and (r.get("feasibility",{}).get("status")=="accepted"
                               or r["status"]=="accepted"):
        return dict(state="feasible",cost=upper)
    bad = r.get("violation",{})
    if bad.get("status")=="accepted" and r["runtime"]=="counterexample":
        return dict(state="conflict",violation=bad["witness"])
    return dict(state="unknown",reason=r.get("reason",r.get("first_failure",r["status"])))


def compare(left,right):
    if left["state"]=="feasible" and right["state"]=="feasible":
        delta = right["cost"]-left["cost"]
        return dict(change="more_expensive" if delta>0 else "cheaper" if delta<0 else "tie",
                    cost_delta=delta)
    if left["state"]=="conflict" and right["state"]=="feasible":
        return dict(change="repair")
    if left["state"]=="feasible" and right["state"]=="conflict":
        return dict(change="regression")
    if left["state"]==right["state"]=="conflict":
        return dict(change="both_infeasible_points")
    return dict(change="unpaired")


def run(root,pin,arm,out):
    models,entry,receipt = validate(root,pin,arm)
    out.mkdir(parents=True,exist_ok=False)
    rows = {}
    parent = trial.digest(receipt)
    proposal = dict(source=entry["source"],parts=[],witnesses={})
    for k,raw in models.items():
        folder = out/k
        start = perf_counter()
        try:
            first = trial.audit(raw,proposal,folder/"initial",parent=parent)
            r = trial.cold(folder/"initial",folder/"cold",first["request"])
            row = dict(evidence(r),request=r["request"],trace=r.get("trace"),program=r.get("program"))
        except (OSError,RuntimeError,ValueError) as exc:
            row = dict(state="unknown",reason=type(exc).__name__+": "+str(exc)[:500])
        row.update(seconds=perf_counter()-start,model=trial.packing.digest(raw))
        trial.write(folder/"result.json",trial.encoded(row))
        rows[k] = row
        print(k,row["state"],row.get("cost",row.get("reason")),round(row["seconds"],2),flush=True)
    result = dict(plan=pin,receipt=parent,agent=receipt["agent"],arm=arm,rows=rows,
                  evaluator=trial.packing.digest(Path(__file__).read_bytes().replace(b"\r\n",b"\n")))
    trial.write(out/"results.json",trial.encoded(result))
    print(trial.digest(result),flush=True)
    return result


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root",type=Path)
    cli.add_argument("arm",choices=["single","paired"])
    cli.add_argument("out",type=Path)
    cli.add_argument("--expect",required=True)
    a = cli.parse_args()
    run(a.root,a.expect,a.arm,a.out)
