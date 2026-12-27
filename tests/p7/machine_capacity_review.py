"""Compare developer failure/revision archives. This does not score participants."""
import argparse
import json
from pathlib import Path

from tests.p7 import machine_capacity as exp, machine_trial as trial
from tests.p7.machine_review import control, read, require

# Independent locations from the declarations and the documented expansion order.
EXPECTED = {"excess":(0,"pick","E+",2),"deficit":(1,"pick","E-",1),
            "cover":(0,"ab","G",1),"upper":(7,"v2","hi",1),
            "lower":(2,"v0","lo",1),"capacity":(6,"three","L",1)}


def inspect(out):
    summary = read(out/"summary.json")
    verified = []
    for label,raw,steps in exp.proposals():
        if label=="capacity":
            steps.append((dict(steps[0][0],source=exp.SCAN),
                          "Observed a capacity excess. Track remaining capacity before selecting a new column."))
        parent = previous = None
        for i,(proposal,reason) in enumerate(steps):
            path = out/label/str(i)
            require(read(path/"design.json")==dict(reason=reason,parent=parent,origin="developer",
                    source=trial.packing.digest(proposal["source"].encode())),"wrong design")
            request = dict(model=trial.packing.digest(raw),contract="optimal",protocol=trial.protocol(),
                           submission=proposal,parent=parent)
            pin = trial.digest(request)
            rejected = label in EXPECTED and i==0
            suboptimal = (label,i) in (("left",0),("right",1))
            value = 0 if label=="capacity" else 3
            row = dict(arm="counterexample" if rejected else "proof" if suboptimal else "A",
                       request=pin,value=value,upper=6)
            r = control(path,row,raw,proposal,parent=parent)
            feedback = read(path/"feedback.json")
            basic = dict(passed=r["status"]=="accepted",upper=r["upper"],lower=r["lower"])
            detailed = dict(basic)
            if rejected:
                index,name,side,residual = EXPECTED[label]
                witness = dict(index=index,name=name,side=side,residual=residual)
                require(r["violation"]["witness"]==witness,"wrong decoded row")
                detailed.update(status="execution_open",location="execution",missing=[],violation=witness)
            elif suboptimal:
                detailed.update(status="invalid_witness",location="globalBound",missing=[])
            require(feedback==dict(fixed=basic,minimal=basic,detailed=detailed),"wrong projection")
            if previous is not None:
                require(previous["program"]!=r["program"] and previous["trace"]!=r["trace"],
                        "unchanged execution")
                prior = read(out/label/"0"/"initial"/"execution.json")
                current = read(path/"initial"/"execution.json")
                require(prior["output"]!=current["output"],"same returned point")
                require(proposal==dict(steps[0][0],source=proposal["source"]),"changed certificate")
            seconds = sum(read(path/tag/"report.json")["seconds"] for tag in ("initial","cold"))
            verified.append(dict(label=label,revision=i,request=pin,model=r["model"],
                                 trace=r["trace"],parent=parent,status=r["status"],upper=r["upper"],
                                 lower=r["lower"],seconds=seconds))
            previous,parent = r,pin
    require(verified==summary,"different summary")
    return dict(scope="developer_only",seconds=sum(r["seconds"] for r in summary),revisions=verified)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    print(json.dumps(inspect(cli.parse_args().out),indent=2))
