"""Negative controls on the public two-run proof. No participant material."""
import argparse
from pathlib import Path

from tests.p7.machine_marginal import SOURCE, STAR, split, transition, trial, witness
from tests.p7.machine_overlap import inputs


def costly_center():
    # Local cost per currently unmet row favors two cheap leaves; selecting
    # the third makes the total 5. The comparison point costs 4.
    raw = STAR.replace(b"a fee 2",b"a fee 4").replace(b"d fee 1",b"d fee 3")
    return raw,dict(source=SOURCE,parts=[],witnesses=dict(
        globalBound=witness([[0,1],[1,1],[2,2],[9,1]],4)))


def run(previous,out):
    out.mkdir(parents=True,exist_ok=False)
    rows = []
    partial = split()
    del partial["witnesses"]["part0Right"]
    _,_,old = next(t for t in inputs() if t[0]=="choose4")
    for tag,label,pin,proposal in (
            ("incomplete","shared","e830270bf16767c271c6d5f7190c0adf8f1b90c6c06aad64bc5d932ef1042f42",partial),
            ("tie","choose4","1dab24d5913e60ede3498cdbd15664ebce6c140d2cbfde0458f8eb707dc47e74",
             dict(old,source=SOURCE))):
        d = out/tag
        r = transition.audit(previous/"overlap"/label/"initial",pin,proposal,d/"initial")
        c = transition.cold(d/"initial",r["request"],d/"cold")
        print(tag,r["status"],r.get("first_failure"),flush=True)
        rows.append(dict(label=tag,request=r["request"],seconds=r["seconds"]+c["seconds"]))
    raw,ref = costly_center()
    d = out/"changed_cost"
    r = trial.audit(raw,ref,d/"initial")
    c = trial.cold(d/"initial",d/"cold",r["request"])
    print("changed cost",r["status"],r["upper"],flush=True)
    rows.append(dict(label="changed_cost",request=r["request"],seconds=r["seconds"]+c["seconds"]))
    d = out/"separate_point"
    goal = dict(kind="optimal",model=trial.packing.digest(raw),value=4)
    r = trial.po.audit(raw,goal,dict(point=[1,0,0,0],parts=[]),ref["witnesses"],d/"initial")
    c = trial.po.replay(d/"initial",d/"cold",r["request"])
    if (r["status"]!="accepted" or
            {k:v for k,v in r.items() if k!="seconds"}!={k:v for k,v in c.items() if k!="seconds"}):
        raise ValueError("different comparison point proof")
    print("separate point",r["status"],goal["value"],flush=True)
    rows.append(dict(label="separate_point",request=r["request"],seconds=r["seconds"]+c["seconds"]))
    trial.write(out/"summary.json",trial.encoded(rows))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("out",type=Path)
    args = cli.parse_args()
    run(args.previous,args.out)
