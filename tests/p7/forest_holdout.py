"""Locked cross-network evaluation. Keep large reports outside the source tree."""
import argparse
import json
from pathlib import Path
import sys
from time import perf_counter_ns

from checks.freeze import verify
from core.math import identity, load
from tests.p7.evidence import compare, require
from tests.p7.facility import FOLDER, parse
from tests.p7.facility_forest import run
from tests.p7.facility_pair import stamp
from tests.p7.forest_selection import PROTOCOL, cost, network_key, protocol, selection
from tests.p7.ufl import read_member
from tests.p7.unweighted import PIN, ROOT

LOCK = "b66badbdcb985ad776326e39568a3196951d1bbbf2253b9df3c05d14499495bb"
INPUTS = "9baecce65f0d67a34ba76994665bec95d3cf6ef2b6e01d8551a68a3171072f67"
RECEIPTS = ROOT/"tests/p7/receipts"


def locked(training=None):
    choice = load(RECEIPTS/"forest-choice.json")
    proof = choice["proof"]
    require(identity("forest-selection",proof)==choice["id"]==LOCK and proof["protocol"]==PROTOCOL,
            "/choice","training lock mismatch")
    if training is not None:
        compare(choice,dict(id=training["id"],proof=training["proof"]),"/choice")
    for name,digest in proof["sources"].items():
        require(stamp(ROOT/"tests/p7"/(name+".py"))==digest,"/source/"+name,"training source changed")
    d = proof["decision"]
    rank = d["ranking"]
    plans = {k:dict(kind="single",rule=k) for k in ("index","max_loss")}
    for mode in ("restart","shared","continue"):
        plans["best_"+mode] = rank[d["best"][mode]]["plan"]
    plans["selected"] = rank[d["selected"]]["plan"]
    compare(list(plans),protocol()["evaluation"]["plans"],"/plans")
    return plans,set(d["groups"].values())


def inputs(folder,seen):
    require(stamp(FOLDER/"ufl.json")==INPUTS,"/inputs","changed UflLib roster")
    files = load(FOLDER/"ufl.json")
    groups = protocol()["evaluation"]["groups"]
    require(set(files)==set(groups),"/inputs","missing evaluation group")
    cases = {}
    seen = set(seen)
    for name in groups:
        data = read_member(folder/"ufl",files[name])
        key = network_key(parse(data.numeric()))
        require(key not in seen,"/inputs/"+name,"overlapping network")
        seen.add(key)
        cases[name] = (key,data)
    return cases


def metrics(name,data,trial,cap):
    result = trial["merge"]
    point = result["decision"]
    value = data.value(point)
    require(value==cost(result["upper"]),"/source/value","source cost mismatch")
    if name.startswith("CLS"):
        # The finite matrix relaxes the missing-edge semantics. Do not use
        # any forbidden edge in a feasible witness for the original problem.
        m,n = data.shape
        require(all(data.costs[i][j]<=3000 for j in range(n) for i in range(m)
                    if point["ship"][j*m+i]),"/source/edge","sentinel assignment")
    lower = cost(result["lower"])
    usage = result["usage"]
    opt = lower==value
    left = cap-usage["work"]
    require(opt or 0<=left<2,"/budget","unfinished search with a full split left")
    return dict(lower=result["lower"],upper=value,gap=result["gap"],optimal=opt,
                twice=value<=2*lower,remaining=left,split_budget_exhausted=not opt,
                assignment=identity("point",point),**usage)


def study(name,data,plans,cap,offset,saved=None):
    names = list(plans)
    order = names[offset:]+names[:offset]
    trials,elapsed,rows = {},{},{}
    if saved is not None:
        require(type(saved) is dict and all(type(saved.get(k)) is dict and set(saved[k])==set(names)
                for k in ("trials","elapsed_ns")),"/archive","incomplete comparison")
    raw = data.numeric()
    for label in order:
        if saved is None:
            start = perf_counter_ns()
            previous = run(raw,plans[label],cap)
            ns = perf_counter_ns()-start
        else:
            previous,ns = saved["trials"][label],saved["elapsed_ns"][label]
            require(type(previous) is dict and type(ns) is int and ns>=0,
                    "/archive/"+label,"missing trial or invalid time")
        trial = run(raw,plans[label],cap,saved=previous)
        rows[label] = metrics(name,data,trial,cap)
        trials[label],elapsed[label] = trial,ns
    if "selected" in trials:
        for label in names:
            if plans[label]==plans["selected"]:
                compare(trials[label],trials["selected"],"/replicate/"+label)
    body = dict(order=order,rows=rows,evidence=identity("forest-trials",trials))
    result = dict(body=body,elapsed_ns=elapsed,trials=trials)
    if saved is not None:
        compare(saved,result,"/archive")
    return result


def evaluate(folder,archive,*,replay=False,training=None):
    before = verify(expect=PIN)
    require(before["status"]=="unchanged","/source","frozen core changed")
    if training is not None:
        full = load(training)
        require(type(full) is dict,"/training","missing training evidence")
        training = selection(folder,saved=full)
    plans,seen = locked(training)
    cases = inputs(folder,seen)
    cap = protocol()["flow_nodes"]
    sources = {k:stamp(ROOT/"tests/p7"/(k+".py")) for k in ("ufl","forest_holdout","evidence")}
    scope = dict(training=LOCK,inputs=INPUTS,protocol=PROTOCOL,sources=sources,plans=plans,
                 cap=cap,timeout_ns=None,networks={k:v[0] for k,v in cases.items()})
    if not replay:
        archive.mkdir()
    bodies,times = {},{}
    for i,(name,(_,data)) in enumerate(cases.items()):
        path = archive/(name+".json")
        saved = load(path) if replay else None
        require(not replay or type(saved) is dict,"/archive/"+name,"expected trials")
        result = study(name,data,plans,cap,i%len(plans),saved)
        if not replay:
            with path.open("x",encoding="ascii") as stream:
                json.dump(result,stream,sort_keys=True,separators=(",",":"))
        bodies[name],times[name] = result["body"],result["elapsed_ns"]
        print(name,"checked",file=sys.stderr,flush=True)
    totals = {label:{k:sum(case["rows"][label][k] for case in bodies.values())
                     for k in ("optimal","twice","work","checks","split_budget_exhausted")}
              for label in plans}
    proof = dict(scope=scope,cases=bodies,totals=totals)
    require(before["current"]==verify(expect=PIN)["current"],"/source","source drift")
    return dict(id=identity("forest-evaluation",proof),proof=proof,elapsed_ns=times)


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder",type=Path)
    cli.add_argument("archive",type=Path)
    cli.add_argument("--replay",action="store_true")
    cli.add_argument("--training",type=Path,help="also revalidate the full development archive")
    args = cli.parse_args()
    try:
        print(json.dumps(evaluate(args.folder,args.archive,replay=args.replay,training=args.training),
                         sort_keys=True,indent=2))
    except (ValueError,OSError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
