"""Organizer-only review of pinned sessions. Never infer isolation or autonomy.

A new replay here is an external audit and is not subtracted from the original
agent's recorded budget. The original account already includes cold replays.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from tests.p7 import machine_session as session, machine_trial as trial, machine_study as study
from tests.p7.machine_review import read, require, review


def metrics(r,baseline):
    """Compare a final submission with its actual injected starting program."""
    if baseline is None:
        return {}
    changed = bool(r.get("program") and r["program"]!=baseline["program"])
    trace = bool(r.get("trace") and r["trace"]!=baseline["trace"])
    gain = None if r["upper"] is None else baseline["upper"]-r["upper"]
    return dict(program_changed=changed,trace_changed=trace,upper_gain=gain,
                proof_repaired=(r["status"]=="accepted" and r.get("program")==baseline["program"]
                                and r.get("trace")==baseline["trace"] and gain==0),
                decision_improved=changed and trace and gain is not None and gain>0)


def replay_round(path,doc,entry,parent,out):
    """Bind the subject of a fresh mathematical replay to the recorded entry."""
    proposal = entry["candidate"]
    study.check_candidate(doc,proposal)
    require(read(path/"submission.json")==entry and type(entry["rationale"]) is str
            and bool(entry["rationale"].strip()),"wrong or undocumented entry")
    raw = doc["model"].encode("ascii")
    req = dict(model=trial.packing.digest(raw),contract="optimal",protocol=trial.protocol(),
               submission=proposal,parent=parent)
    pin = trial.digest(req)
    require(read(path/"initial"/"request.json",pin)==req,"unrelated submission")
    r = trial.cold(path/"initial",out,pin)
    old = read(path/"cold"/"report.json")
    require({k:v for k,v in r.items() if k!="seconds"}=={k:v for k,v in old.items() if k!="seconds"}
            and trial.artifacts(path/"cold")==r["artifacts"],"different original cold evidence")
    arm = doc["arm"] if doc["arm"] in study.CONDITIONS else "detailed"
    feedback = study.project(r,arm)
    require(read(path/"feedback.json")==feedback,"different feedback")
    item = dict(parent=parent,request=pin,entry=trial.digest(entry),shape=r.get("shape"),
                trace=r.get("trace"),status=r["status"],upper=r["upper"],lower=r["lower"],
                feedback=trial.digest(feedback))
    return r,item


def inspect_session(root,head,doc,pin,out,baseline):
    history,totals,closed = session.restore(root,doc,pin,head)
    limit = doc.get("remaining_attempts",doc["common"]["limits"]["attempts"])
    require(0<len(history)<=limit,"invalid attempt count")
    rows,checked = [],[]
    parent = trial.digest(doc.get("initial",{}))
    for i,entry in enumerate(history):
        folder = root/str(i)
        receipt = read(folder/"receipt.json")
        state = receipt["state"]
        require(state in ("passed","unresolved","over_budget","execution_failed")
                and bool(receipt["exceeded"])==(state=="over_budget")
                and receipt["closed"]==(i+1>=limit or state!="unresolved"),"inconsistent receipt")
        if state in ("over_budget","execution_failed"):
            require(i==len(history)-1,"submission after terminal failure")
            if state=="execution_failed":
                require((folder/"failure.json").is_file(),"missing failure record")
            continue
        run = folder/"run"
        r,row = replay_round(run/str(i),doc,entry,parent,out/str(i))
        checked.append(r)
        rows.append(row)
        parent = row["request"]
        result = read(run/"result.json")
        require(result["packet"]==pin and result["rows"]==rows
                and 0<=result["seconds"]<=receipt["check_seconds"]
                and (state=="passed")==(r["status"]=="accepted"),"different run history")
    final = dict(state=state if closed else "in_progress",head=head,attempts=len(history),
                 totals=totals,rounds=rows,final=None)
    if closed and state in ("passed","unresolved"):
        last = checked[-1]
        final["final"] = dict(request=last["request"],upper=last["upper"],lower=last["lower"],
                              status=last["status"],shape=last.get("shape"),
                              **metrics(last,baseline))
    return final


def contrast(a,b):
    """Only compare completed runs. Positive gains favor the first condition."""
    left,right = a["final"],b["final"]
    if left is None or right is None:
        return dict(proof="unpaired",upper="unpaired",reason=[a["state"],b["state"]])
    def rank(delta):
        return "win" if delta>0 else "loss" if delta<0 else "tie"
    score = int(left["status"]=="accepted")-int(right["status"]=="accepted")
    valid = left["upper"] is not None and right["upper"] is not None
    return dict(proof=rank(score),upper=rank(right["upper"]-left["upper"]) if valid else "unpaired")


def cohort(study_dir,plan_pin,registry,root,out):
    original = review(study_dir,plan_pin)
    plan = read(study_dir/"plan.json",plan_pin)
    trial.po.fields(registry,["plan","heads"])
    heads = registry["heads"]
    require(registry["plan"]==plan_pin and type(heads) is dict and heads.keys()<=plan["packets"].keys(),
            "different cohort or unregistered packet")
    require(root.is_dir() and not root.is_symlink(),"missing or linked session root")
    found = set()
    for p in root.rglob("*"):
        require(not p.is_symlink(),"linked session evidence")
        if p.name in ("entry.json","receipt.json"):
            found.add(p.parent.parent.relative_to(root).as_posix())
    require(found==set(heads),"missing or unlisted session")
    out.mkdir(parents=True,exist_ok=False)
    results = {}
    for key,pin in plan["packets"].items():
        if key not in heads:
            results[key] = dict(state="not_submitted",final=None)
            continue
        packet = read(study_dir/"packets"/key/"packet.json",pin)
        baseline = None
        if packet["arm"] in study.CONDITIONS:
            label,_,mode,_ = key.split("/")
            baseline = read(study_dir/"organizer"/label/mode/"initial"/"report.json")
        results[key] = inspect_session(root/key,heads[key],packet,pin,out/key,baseline)
    groups = {}
    for ref in original["controls"]:
        if ref["mode"]=="A":
            continue
        for seed in study.SEEDS:
            key = f'{ref["label"]}/{seed}/{ref["mode"]}'
            groups[key] = {a+"-vs-"+b:contrast(results[key+"/"+a],results[key+"/"+b])
                           for a,b in combinations(("detailed","minimal","fixed"),2)}
    return dict(plan=plan_pin,scope="recorded_outcomes_only",isolation="not_attested",
                resources="runner_reported",autonomy="undetermined",feedback_advantage="undetermined",
                states=dict(Counter(r["state"] for r in results.values())),results=results,groups=groups)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("study","registry","sessions","out"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--plan",required=True)
    cli.add_argument("--expect",required=True)
    args = cli.parse_args()
    index = read(args.registry,args.expect)
    result = cohort(args.study,args.plan,index,args.sessions,args.out)
    trial.write(args.out/"outcomes.json",trial.encoded(result))
    print(json.dumps(dict(states=result["states"],groups=len(result["groups"]))))
