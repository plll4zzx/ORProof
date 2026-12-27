"""Organizer ablation of the first public assignment scan, outside trial scoring."""
import argparse
from pathlib import Path

from tests.p7 import machine_public as public, machine_trial as trial
from tests.p7.machine_controls import MATCH, reprice, study_cases, witness
from tests.p7.machine_review import require
from tests.p7.machine_rows import cases


def fixtures(source):
    require(source.count("while i < n ")==1,"expected one full scan")
    restricted = source.replace("while i < n ","while i < 4 ")
    for label,raw,proposal,_ in cases():
        if label.startswith("assignment") or label=="collision":
            yield label,raw,dict(proposal,source=source)
            if label=="assignment2":
                yield "restricted",raw,dict(proposal,source=restricted)
                yield "reference",raw,dict(proposal,source=MATCH)
    raw = next(raw for label,raw,_ in study_cases() if label=="assignment2")
    small = b"".join(line for line in raw.splitlines(keepends=True)
                     if not line.startswith((b" e ",b" f ",b" UP u e ",b" UP u f ")))
    def candidate(rows,program):
        return dict(source=program,parts=[],witnesses=dict(globalBound=witness(rows,3)))
    yield "small",small,candidate([[1,1],[3,2],[10,2],[12,5]],source)
    new = reprice(raw,[5,4,6,2,1,6,0])
    rows = [[1,1],[3,2],[8,4],[10,2],[12,5],[18,4]]
    yield "repriced",new,candidate(rows,source)
    yield "truncated",new,candidate(rows,restricted)
    yield "paired",new,candidate(rows,MATCH)


def run(response,pin,out):
    payload = response.read_bytes()
    require(trial.packing.digest(payload)==pin,"different participant response")
    src = public.parse(payload)["candidate"]["source"]
    out.mkdir(parents=True,exist_ok=False)
    results = {}
    for label,raw,candidate in fixtures(src):
        folder = out/label
        first = trial.audit(raw,candidate,folder/"initial",parent=pin)
        r = trial.cold(folder/"initial",folder/"cold",first["request"])
        execution = public.read(folder/"cold"/"execution.json",r["trace"])
        item = dict(model=r["model"],request=r["request"],program=r["program"],trace=r["trace"],
                    status=r["status"],lower=r["lower"],upper=r["upper"],
                    loops=sum(e["op"]=="while" and e["taken"] for e in execution["trace"]),
                    violation=r.get("violation",{}).get("witness"),
                    seconds=first["seconds"]+r["seconds"])
        results[label] = item
        print(label,item["status"],item["lower"],item["upper"],item["loops"],item["violation"],flush=True)
    trial.write(out/"ablation.json",trial.encoded(dict(response=pin,results=results,
        scope="developer_transfer",certificates="organizer",family="open")))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("response",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--expect",required=True)
    args = parser.parse_args()
    run(args.response,args.expect,args.out)
