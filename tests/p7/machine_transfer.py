"""Organizer-only perturbations for the public binary MPS controls.

This is a fixture generator. Each new input and proposal must go through the
normal machine and proof path. No mathematical conclusion travels by renaming.
"""
import argparse
from copy import deepcopy
from pathlib import Path

from tests.p7 import machine_trial as trial
from tests.p7.machine_controls import study_cases


def variant(raw, ref, order):
    data = trial.table(raw)
    n = data["n"]
    if (any(type(j) is not int for j in order) or sorted(order)!=list(range(n))
            or set(ref)!={"source","parts","witnesses"}):
        raise ValueError("expected a permutation and a linear bound proposal")
    head,tail = raw.decode("ascii").split("\nCOLUMNS\n")
    cols,tail = tail.split("\nRHS\n")
    rhs,tail = tail.split("\nBOUNDS\n")
    bounds,ending = tail.split("\nENDATA\n")
    start,*body,end = cols.splitlines()
    if ending.strip() or start.split()[1:]!=["'MARKER'","'INTORG'"] or end.split()[1:]!=["'MARKER'","'INTEND'"]:
        raise ValueError("expected one integer block")
    blocks = {}
    for line in body:
        key,*terms = line.split()
        if "'MARKER'" in terms:
            raise ValueError("nested marker")
        blocks.setdefault(key,[]).append(terms)
    if len(blocks)!=n:
        raise ValueError("unexpected columns")
    names = {key:f"item{i}" for i,key in enumerate(blocks)}
    lines = [head,"COLUMNS",start]
    for old in order:
        key = list(blocks)[old]
        lines.extend(" "+" ".join([names[key],*terms]) for terms in blocks[key])
    lines.extend([end,"RHS",rhs,"BOUNDS"])
    for line in bounds.splitlines():
        kind,group,key,*terms = line.split()
        lines.append(" "+" ".join([kind,group,names[key],*terms]))
    model = ("\n".join(lines)+"\nENDATA\n"+ending).encode("ascii")

    # Form index zero denotes the constant. Bound rows follow structural rows.
    inverse = {old:new for new,old in enumerate(order)}
    base = data["m"]-2*n
    proposal = deepcopy(ref)
    for part in proposal["parts"]:
        for field in ("form","split"):
            if field in part:
                part[field] = sorted([[inverse[i-1]+1 if i else 0,c] for i,c in part[field]])
    for proof in proposal["witnesses"].values():
        proof["rows"] = sorted([[i if i<base else base+2*inverse[(i-base)//2]+(i-base)%2,w]
                                for i,w in proof["rows"]])
    return model,proposal


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    rows = []
    for label,raw,ref in study_cases():
        n = trial.table(raw)["n"]
        parent = trial.digest(dict(model=trial.packing.digest(raw),contract="optimal",
                                   protocol=trial.protocol(),submission=ref,parent=None))
        for mode,order in [("rename",list(range(n))),("rotate",[n-1,*range(n-1)])]:
            model,submission = variant(raw,ref,order)
            folder = out/label/mode
            r = trial.audit(model,submission,folder/"initial",parent=parent)
            c = trial.cold(folder/"initial",folder/"cold",r["request"])
            row = dict(label=label,mode=mode,order=order,parent=parent,request=r["request"],
                       model=r["model"],source=trial.packing.digest(ref["source"].encode()),
                       status=r["status"],runtime=r.get("runtime"),failure=r.get("first_failure"),
                       lower=r["lower"],upper=r["upper"],seconds=r["seconds"]+c["seconds"])
            rows.append(row)
            print(label,mode,r["status"],r["upper"],flush=True)
    trial.write(out/"transfer.json",trial.encoded(rows))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    run(cli.parse_args().out)
