"""Link developer transfer records to pinned public controls. No participant score."""
import argparse
import json
from pathlib import Path

from tests.p7 import machine_rows, machine_trial as trial
from tests.p7.machine_review import control, read, require, review
from tests.p7.machine_transfer import study_cases, variant


def check(folder,raw,proposal,parent,value,negative,row):
    pin = trial.digest(dict(model=trial.packing.digest(raw),contract="optimal",
                            protocol=trial.protocol(),submission=proposal,parent=parent))
    arm = "counterexample" if negative else "A"
    r = control(folder,dict(request=pin,arm=arm,value=value),raw,proposal,parent=parent)
    times = [read(folder/tag/"report.json")["seconds"] for tag in ("initial","cold")]
    require(all(row[k]==r[k] for k in ("request","parent","model","status","upper","lower"))
            and row["failure"]==r.get("first_failure") and row["seconds"]==sum(times),
            "incorrect transfer summary")
    return r


def indexed(path,keys,count):
    rows = read(path)
    data = {tuple(row[k] for k in keys):row for row in rows}
    require(len(data)==len(rows)==count,"duplicate or missing record")
    return data


def compare(study,pin,transfer,rows):
    original = review(study,pin)
    refs = {r["label"]:r for r in original["controls"] if r["mode"]=="A"}
    changes = indexed(transfer/"transfer.json",["label","mode"],2*len(refs))
    scans = indexed(rows/"rows.json",["label"],len(refs)+1)
    fixed = {}
    for label,raw,ref in study_cases():
        n = trial.table(raw)["n"]
        before = refs[label]
        for mode,order in [("rename",list(range(n))),("rotate",[n-1,*range(n-1)])]:
            row = changes[label,mode]
            model,proposal = variant(raw,ref,order)
            require(row["order"]==order and row["source"]==trial.packing.digest(ref["source"].encode())
                    and proposal["source"]==ref["source"],"changed source or permutation")
            rejected = mode=="rotate" and label.startswith("assignment")
            r = check(transfer/label/mode,model,proposal,before["request"],before["upper"],rejected,row)
            require(row["runtime"]==r["runtime"],"different execution status")
            if mode=="rotate":
                fixed[label] = (model,proposal,r)
    results = []
    for label,model,new,parent in machine_rows.cases():
        collision = label=="collision"
        if collision:
            require(parent is None,"stress test mixed with paired cases")
            value = prior = None
        else:
            raw,old,prior = fixed[label]
            require(raw==model and parent==prior["request"] and new==dict(old,source=machine_rows.SOURCE)
                    and new["source"]!=old["source"],"not a program-only revision")
            value = refs[label]["upper"]
        after = check(rows/label,model,new,parent,value,collision,scans[label,])
        if prior:
            require(prior["trace"]!=after["trace"] and prior["program"]!=after["program"],
                    "no change in execution")
        results.append(dict(label=label,previous=prior and prior["status"],current=after["status"],
                            parent=parent,request=after["request"],upper=after["upper"]))
    return dict(plan=pin,scope="developer_archive_only",results=results,
                transfer_seconds=sum(item["seconds"] for item in changes.values()),
                scan_seconds=sum(item["seconds"] for item in scans.values()))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("study","transfer","rows"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--expect",required=True)
    args = cli.parse_args()
    print(json.dumps(compare(args.study,args.expect,args.transfer,args.rows),indent=2))
