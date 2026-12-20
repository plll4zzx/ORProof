"""Select a two-run allocation from fully replayed development prefixes only."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

from checks.freeze import verify
from core.math import canonical, identity, load, scalar
from tests.p7 import facility_pair
from tests.p7.evidence import compare, require
from tests.p7.facility import FOLDER, MANIFEST, study
from tests.p7.unweighted import PIN, ROOT

PROTOCOL = "3fc84afebd19c5e18969768980c6d3bf751fa568c11ab09102ae7af16310e941"
ARCHIVE = ROOT/"tests/p7/receipts/facility-allocation.json"


def protocol():
    file = FOLDER/"allocation.json"
    require(facility_pair.stamp(file) == PROTOCOL, "/protocol", "selection protocol changed")
    return load(file)


def cost(x):
    return scalar("Rat", x, "/cost")


def limits(spec, switch):
    cap = spec["node_limit_per_policy"]
    require(type(switch) is int and switch in spec["switch_after_splits"],"/switch","invalid split index")
    # Each independent root consumes a node. Each complete split consumes two.
    return {spec["mixture"][0]:switch,spec["mixture"][1]:(cap-2)//2-switch}


def prefixes(trial):
    """Host-only helper for a full deterministic trajectory verified by study()."""
    rows = trial["nodes"]
    frontier, seen, history = {}, {}, []
    best = None
    for i,node in enumerate(rows):
        path = tuple(map(tuple,node["path"]))
        if i % 2 == 1:
            del frontier[seen[path[:-1]]]
        seen[path] = i
        if node["lower"] is not None:
            frontier[i] = cost(node["lower"])
            value = cost(node["upper"])
            best = value if best is None else min(best,value)
        if i % 2 == 0:
            require(frontier and best is not None, "/prefix", "training needs feasible tasks")
            history.append((min(frontier.values()),best,i+1))
    compare([canonical(history[-1][0]),canonical(history[-1][1])],
            [trial["lower"],trial["upper"]],"/prefix")
    return history


def rank(spec, training):
    require(list(training)==spec["training"],"/training","missing or unexpected development case")
    trajectories = {name:{rule:prefixes(cases[rule]) for rule in spec["mixture"]}
                    for name,cases in training.items()}
    scores = []
    for switch in spec["switch_after_splits"]:
        budget = limits(spec,switch)
        exact, twice, work, loss = 0, 0, 0, Fraction(0)
        for paths in trajectories.values():
            checkpoints = [paths[k][min(n,len(paths[k])-1)] for k,n in budget.items()]
            lo = max(v[0] for v in checkpoints)
            hi = min(v[1] for v in checkpoints)
            require(0 <= lo <= hi, "/conflict", "incompatible development evidence")
            exact += lo==hi
            twice += hi<=2*lo
            loss += (hi-lo)/hi if hi else 0
            work += sum(v[2] for v in checkpoints)
        scores.append(dict(switch=switch,limits=budget,optimal=exact,twice=twice,
                           gap_sum=canonical(loss),work=work))
    winner = min(scores,key=lambda r:(-r["optimal"],-r["twice"],cost(r["gap_sum"]),r["work"],r["switch"]))
    return dict(candidates=scores, selected=winner["switch"],
                training_nodes=sum(len(t["nodes"]) for ts in training.values() for t in ts.values()),
                source="replayed_prefixes", score_work="projected_not_new_searches")


def selection(folder, paired, *, saved=None):
    before = verify(expect=PIN)
    require(before["status"]=="unchanged","/source","core drift")
    spec = protocol()
    require(type(paired) is dict,"/pair","missing archived development study")
    verified = facility_pair.evaluate(folder,paired)
    raw = (folder/"cap41.txt").read_bytes()
    require(sha256(raw).hexdigest()==MANIFEST["sha256"],"/cap41","input changed")
    trials = verified["result"]["trials"]
    development = {"cap41":{}}
    for rule in spec["baselines"]:
        original = None
        if saved is not None:
            require(type(saved) is dict and type(saved.get("cap41")) is dict and
                    type(saved["cap41"].get(rule)) is dict,"/cap41","missing training trajectory")
            original = saved["cap41"][rule]
        development["cap41"][rule] = study(raw,15,original,rule=rule)
    for name in spec["training"][1:]:
        development[name] = {k:trials[k][name] for k in spec["baselines"]}
    decision = rank(spec,development)
    roster = {name:row["index"]["scope"]["instance"] for name,row in development.items()}
    require(len(set(roster.values()))==len(roster),"/training","duplicate development task")
    result = dict(schema="orproof.facility-selection.v1", protocol=PROTOCOL,
                  paired=verified["evidence"], cap41=development["cap41"], instances=roster,
                  decision=decision, implementation=facility_pair.stamp(Path(__file__)))
    result["id"] = identity("facility-selection", result)
    if saved is not None:
        compare(saved,result,"/selection")
    require(before["current"]==verify(expect=PIN)["current"],"/source","source changed during run")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--replay",type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict,"/selection","expected selection record")
        result = selection(args.folder,load(args.folder/"paired-location-results.json"),saved=saved)
        print(json.dumps(result,sort_keys=True,separators=(",",":")))
    except (ValueError,OSError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
