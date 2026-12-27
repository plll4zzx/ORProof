"""Public transfer and a shared-cost counterexample for one unchanged program."""
import argparse
from pathlib import Path

from tests.p7.machine_capacity import witness
from tests.p7.machine_regret import SOURCE
from tests.p7.machine_rows import cases, trial

# The center covers all rows for 2. Each leaf costs 1 but covers only one row.
STAR = b"""NAME shared
ROWS
 N fee
 G ab
 G ac
 G ad
COLUMNS
 start 'MARKER' 'INTORG'
 a fee 2 ab 1
 a ac 1 ad 1
 b fee 1 ab 1
 c fee 1 ac 1
 d fee 1 ad 1
 end 'MARKER' 'INTEND'
RHS
 rhs ab 1 ac 1
 rhs ad 1
BOUNDS
 UP u a 1
 UP u b 1
 UP u c 1
 UP u d 1
ENDATA
"""


def inputs():
    for label,raw,ref,_ in cases():
        if label in ("choose4","cover2"):
            yield label,raw,dict(ref,source=SOURCE)
    # Sum the first two cover rows and the lower bound for d.
    yield "shared",STAR,dict(source=SOURCE,parts=[],
                              witnesses=dict(globalBound=witness([[0,1],[1,1],[9,1]],2)))


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    rows = []
    for label,raw,proposal in inputs():
        folder = out/label
        r = trial.audit(raw,proposal,folder/"initial")
        cold = trial.cold(folder/"initial",folder/"cold",r["request"])
        rows.append(dict(label=label,request=r["request"],status=r["status"],program=r["program"],
                         model=r["model"],lower=r["lower"],upper=r["upper"],failure=r.get("first_failure"),
                         seconds=r["seconds"]+cold["seconds"]))
        print(label,r["status"],r["upper"],flush=True)
    # A separate point proof. This is not the result of the executed program.
    folder = out/"reference"
    goal = dict(model=trial.packing.digest(STAR),kind="optimal",value=2)
    ref = next(item for name,_,item in inputs() if name=="shared")
    r = trial.po.audit(STAR,goal,dict(point=[1,0,0,0],parts=[]),ref["witnesses"],folder/"initial")
    cold = trial.po.replay(folder/"initial",folder/"cold",r["request"])
    if (r["status"]!="accepted" or
            {k:v for k,v in r.items() if k!="seconds"}!={k:v for k,v in cold.items() if k!="seconds"}):
        raise ValueError("different point proof")
    index = dict(executions=rows,reference=dict(goal=goal,request=r["request"],status=r["status"],
                                              seconds=r["seconds"]+cold["seconds"]))
    trial.write(out/"summary.json",trial.encoded(index))
    print("separate point",r["status"],goal["value"],flush=True)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    run(cli.parse_args().out)
