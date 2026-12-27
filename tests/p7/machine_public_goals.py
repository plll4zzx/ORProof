"""Post-hoc obligation coverage for the first public B/C submissions.

Check graph and control coverage, without certifying any mathematical claim.
The optimality runs themselves are replayed by machine_public_review.
"""
import argparse
from pathlib import Path

from tests.p7 import machine_public_review as review, machine_trial as trial
from tests.p7.machine_review import read, require
from tests.test_p7_machine_matrix import required

# Expected part count, branch visits, ranks including the exit and static sites.
EXPECTED = {
    "choose2/17/B": (1,2,[2,1,0],["while","if"]),
    "choose2/17/C": (0,3,[3,2,1,0],["while","if"]),
    "assignment2/17/B": (0,1,[],["if"]),
    "assignment2/17/C": (0,14,list(range(7,-1,-1)),["while","if","if"]),
    "cover2/17/B": (0,2,[2,1,0],["while","if"]),
    "cover2/17/C": (0,2,[2,1,0],["while","if"]),
}


def observe(path,expected):
    count,branches,ranks,sites = expected
    raw = (path/"input.mps").read_bytes()
    report = read(path/"report.json")
    request = read(path/"request.json",report["request"])
    ref = request["submission"]
    execution = trial.execute(raw,ref["source"])
    require(report["status"]=="accepted" and trial.digest(execution[-1])==report["trace"]
            and request["model"]==trial.packing.digest(raw),"wrong run")
    ctl = trial.trace_goals.outline(execution[2],execution[-1])
    visits = [v["rank"] for v in ctl["visits"]]
    events = (visits.count(None)==branches and [x for x in visits if x is not None]==ranks
              and [x["operation"] for x in ctl["sites"]]==sites)
    result = dict(request=report["request"],trace=report["trace"],events=events,visits=visits,goals={})
    for kind in ("upper","lower","optimal"):
        goal = dict(kind=kind,model=request["model"],value=report["upper"])
        proposal = dict(ref,witnesses={}) if kind=="upper" else ref
        actual,pending,code,names,_ = trial.linked_module(raw,goal,proposal,execution)
        graph = {node["name"]:node["depends"] for node in actual}
        target = required(count,kind)
        cuts = []
        for key in target:
            if key=="globalBound" or key.startswith("part"):
                witnesses = {k:v for k,v in proposal["witnesses"].items() if k!=key}
                _,need,src,claims,_ = trial.linked_module(raw,goal,dict(proposal,witnesses=witnesses),execution)
                cuts.append(dict(removed=key,missing=need,emitted=src is not None or bool(claims)))
        result["goals"][kind] = dict(omitted=sorted(target.keys()-graph.keys()),
            extra=sorted(graph.keys()-target.keys()),duplicates=len(actual)-len(graph),pending=pending,
            wrong_edges=sorted(k for k in graph.keys()&target.keys() if graph[k]!=target[k]),
            linked=bool(code) and {"controlCatalog","controlCovered","checkedVisits","inputLink",
                                   "certifiedResult"}<=set(names),cuts=cuts)
    return result


def run(root,snapshot,out):
    require(review.inventory(root,snapshot["delivery"])==snapshot,"changed snapshot")
    rows = {k:observe(root/k/"0"/"run"/"0"/"initial",v) for k,v in EXPECTED.items()}
    with out.open("xb") as f:
        f.write(trial.encoded(dict(snapshot=trial.digest(snapshot),scope="generation_only",rows=rows)))
    for k,row in rows.items():
        require(row["events"],"control discrepancy: "+k)
        for kind,g in row["goals"].items():
            require(g["linked"] and not any(g[key] for key in
                ("omitted","extra","duplicates","pending","wrong_edges")) and
                all(c["missing"]==[c["removed"]] and not c["emitted"] for c in g["cuts"]),
                "graph discrepancy: "+k+"/"+kind)
    print(len(rows),sum(len(g["cuts"]) for row in rows.values() for g in row["goals"].values()))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("root","snapshot","out"):
        cli.add_argument(name,type=Path)
    cli.add_argument("--expect",required=True)
    a = cli.parse_args()
    run(a.root,read(a.snapshot,a.expect),a.out)
