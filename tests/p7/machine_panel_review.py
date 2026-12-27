"""Re-run both public arms from their separately pinned submissions."""
import argparse
from pathlib import Path
from tests.p7 import machine_panel as panel, machine_trial as trial
from tests.p7.machine_review import read, require


def review(root,plan,single,paired,out):
    out.mkdir(parents=True,exist_ok=False)
    rows,agents = {},set()
    for arm,pin in (("single",single),("paired",paired)):
        models,entry,receipt = panel.validate(root/"trial",plan,arm)
        parent = trial.digest(receipt)
        doc = read(root/arm/"results.json",pin)
        agent = receipt["agent"]
        require(agent not in agents and doc["agent"]==agent and doc["arm"]==arm
                and doc["plan"]==plan and doc["receipt"]==parent
                and set(doc["rows"])==set(models) and doc["evaluator"]==
                trial.packing.digest(Path(panel.__file__).read_bytes().replace(b"\r\n",b"\n")),
                "different evaluator, agent, plan, receipt or coverage")
        agents.add(agent)
        rows[arm] = {}
        proposal = dict(source=entry["source"],parts=[],witnesses={})
        for key,raw in models.items():
            recorded = doc["rows"][key]
            model = trial.packing.digest(raw)
            folder = root/arm/key
            require(recorded["model"]==model and read(folder/"result.json")==recorded,
                    "changed model or recorded result")
            if "request" not in recorded:
                require(recorded["state"]=="unknown","unproved claim")
                rows[arm][key] = dict(state="unknown")
                continue
            request = trial.digest(dict(model=model,contract="optimal",protocol=trial.protocol(),
                                        submission=proposal,parent=parent))
            require(recorded["request"]==request,"different program or parent")
            result = trial.cold(folder/"initial",out/arm/key,request)
            row = panel.evidence(result)
            expected = dict(row,request=request,trace=result.get("trace"),
                            program=result.get("program"),seconds=recorded["seconds"],model=model)
            require(trial.encoded(recorded)==trial.encoded(expected),"changed grade")
            rows[arm][key] = row
    changes = {k:panel.compare(v,rows["paired"][k]) for k,v in rows["single"].items()}
    sheet = dict(plan=plan,single=single,paired=paired,scope="public_exploratory",
                 resource_usage="not_attested",changes=changes,
                 comparable=sum(r["change"]!="unpaired" for r in changes.values()))
    trial.write(out/"review.json",trial.encoded(sheet))
    return sheet


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root",type=Path)
    cli.add_argument("out",type=Path)
    for arg in ("plan","single","paired"):
        cli.add_argument("--"+arg,required=True)
    print(trial.digest(review(**vars(cli.parse_args()))))
