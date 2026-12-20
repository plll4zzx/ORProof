"""Freeze the development decision before comparing two policies and their allocation."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from time import perf_counter_ns

from checks.freeze import verify
from core.math import canonical, identity, load
from tests.p7 import relocation
from tests.p7.evidence import compare, require
from tests.p7.facility import FOLDER, parse, study
from tests.p7.facility_merge import exchange
from tests.p7.facility_pair import stamp
from tests.p7.facility_selection import ARCHIVE, cost, limits, protocol, selection
from tests.p7.unweighted import PIN, ROOT

WINNER = "60d984a7b00f661de5db307ffa41e98f2a89906ea5ad3c790142988df2bc5087"
INPUTS = "270be73ae24c81bf9686651a07a28a9769d7c6be6a7ab697c97dbf0f1d652dd7"


def locked(folder):
    saved = load(ARCHIVE)
    require(type(saved) is dict and saved.get("id")==WINNER, "/selection", "unrecognized selection")
    result = selection(folder,load(folder/"paired-location-results.json"),saved=saved)
    require(result["id"] == WINNER, "/selection", "recomputed development decision differs")
    return result


def read_cases(folder, spec, trained):
    require(stamp(FOLDER/"evaluation.json")==INPUTS,"/roster","evaluation digests changed")
    digests = load(FOLDER/"evaluation.json")
    require(set(spec["evaluation"])==set(digests),"/roster","missing or extra input")
    seen = set(trained["instances"].values())
    cases = {}
    for label in spec["evaluation"]:
        raw = (folder/(label+".txt")).read_bytes()
        require(sha256(raw).hexdigest()==digests[label],"/data/"+label,"input bytes changed")
        instance = parse(raw)
        require(instance.id not in seen,"/data/"+label,"repeated canonical instance")
        seen.add(instance.id)
        cases[label] = raw
    return cases


def policies(spec, switch):
    cap = spec["node_limit_per_policy"]
    plans = {k:{k:(cap-1)//2} for k in spec["baselines"]}
    plans["allocation"] = limits(spec,switch)
    for plan in plans.values():
        require(sum(1+2*n for n in plan.values()) <= cap,"/limit","node limit exceeded")
    return plans


def run_case(raw, plan, cap, saved=None):
    """Recheck the exact receipts of every scheduled attempt, with no new search on replay."""
    if saved is None:
        start = perf_counter_ns()
        trials = {rule:study(raw,n,rule=rule) for rule,n in plan.items()}
        search_ns = perf_counter_ns()-start
        start = perf_counter_ns()
        merged = exchange(raw,plan,trials,cap)
        replay_ns = perf_counter_ns()-start
    else:
        require(type(saved) is dict and type(saved.get("merge")) is dict and
                type(saved.get("trials")) is dict,"/trial","expected full trials and merge")
        trials = saved["trials"]
        merged = exchange(raw,plan,trials,cap,saved=saved["merge"])
        search_ns,replay_ns = saved.get("search_ns"),saved.get("replay_ns")
        require(all(type(v) is int and v >= 0 for v in (search_ns,replay_ns)),
                "/time","invalid observation")
    row = dict(trials=trials,merge=merged,search_ns=search_ns,replay_ns=replay_ns)
    if saved is not None:
        compare(saved,row,"/trial")
    return row


def summarize(runs, plans):
    scores = {}
    for policy in plans:
        rows = [one[policy]["merge"] for one in runs.values()]
        scores[policy] = dict(optimal=sum(v["status"]=="optimal" for v in rows),
            within=sum(v["status"] in ("optimal","within_bound") for v in rows),
            work=sum(v["usage"]["work"] for v in rows), checks=sum(v["usage"]["checks"] for v in rows),
            unproved=[label for label,r in runs.items() if r[policy]["merge"]["status"]!="optimal"])
    high = max(q["optimal"] for q in scores.values())
    differences = {}
    for label,group in runs.items():
        allocation = group["allocation"]["merge"]
        differences[label] = {}
        for policy in plans:
            if policy == "allocation":
                continue
            control = group[policy]["merge"]
            differences[label][policy] = {
                k:None if allocation[k] is None or control[k] is None
                else canonical(cost(allocation[k])-cost(control[k])) for k in ("lower","upper","gap")}
    return dict(by_policy=scores,leaders=[p for p,q in scores.items() if q["optimal"]==high],
                allocation_minus_control=differences)


def compare_policies(spec, plans, cases, saved=None):
    require(list(cases)==spec["evaluation"],"/evaluation","wrong evaluation roster")
    runs,order = {},{}
    if saved is not None:
        require(type(saved) is dict and type(saved.get("runs")) is dict and set(saved["runs"])==set(cases),
                "/runs","trial roster mismatch")
    for i,(label,raw) in enumerate(cases.items()):
        k = i % len(plans)
        order[label] = list(plans)[k:]+list(plans)[:k]
        runs[label] = {}
        if saved is not None:
            group = saved["runs"][label]
            require(type(group) is dict and set(group)==set(plans) and
                    all(type(row) is dict for row in group.values()),"/runs/"+label,"missing policy")
        for policy in order[label]:
            row = None if saved is None else group[policy]
            runs[label][policy] = run_case(raw,plans[policy],spec["node_limit_per_policy"],row)
    result = dict(runs=runs,order=order,summary=summarize(runs,plans),times="unattested_not_ranked")
    if saved is not None:
        compare(saved,result,"/comparison")
    return result


def evaluate(folder, saved=None):
    before = verify(expect=PIN)
    require(before["status"]=="unchanged","/source","core drift")
    spec = protocol()
    trained = locked(folder)
    plans = policies(spec,trained["decision"]["selected"])
    paths = [ROOT/"tests/p7"/(name+".py") for name in
             ("facility","facility_pair","bounds","facility_merge","facility_selection","facility_holdout")]
    scope = dict(schema="orproof.facility-holdout.v1", baseline=PIN, selection=WINNER,
                 plans=plans, public=True, independent_selection="unverified",
                 split="fixed_fee_variants",
                 evaluation_inputs=stamp(FOLDER/"evaluation.json"),
                 sources={p.name:stamp(p) for p in paths})
    if saved is not None:
        require(type(saved) is dict and type(saved.get("comparison")) is dict,"/report","missing comparison")
        scope = relocation.replay_scope(scope, saved.get("scope"))
    cases = read_cases(folder,spec,trained)
    comparison = compare_policies(spec,plans,cases,None if saved is None else saved["comparison"])
    proofs = {name:{p:row["merge"] for p,row in rows.items()} for name,rows in comparison["runs"].items()}
    key = identity("facility-holdout",[scope,proofs,comparison["summary"]])
    result = dict(scope=scope,comparison=comparison,evidence=key)
    require(before["current"]==verify(expect=PIN)["current"],"/source","source changed during run")
    if saved is not None:
        compare(saved,result,"/report")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--replay",type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict,"/report","expected evaluation receipt")
        result = evaluate(args.folder,saved)
        print(json.dumps(result,sort_keys=True,separators=(",",":")))
    except (ValueError,OSError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
