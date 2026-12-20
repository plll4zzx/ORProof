"""Choose among non-restarting, dual-root, shared-root, and in-place switching policies."""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

from checks.freeze import verify
from core.math import canonical, identity, load
from tests.p7.evidence import compare, require
from tests.p7.facility import FOLDER, MANIFEST, parse
from tests.p7.facility_forest import run, schedule
from tests.p7.facility_pair import DATA, stamp
from tests.p7.facility_selection import cost, prefixes
from tests.p7.facility_holdout import INPUTS
from tests.p7.unweighted import PIN, ROOT

PROTOCOL = "4452aa243d20ddde00cd1ecb46f950d40e07106509ab7e88cfa7ce0e3c12cf8e"


def protocol():
    require(stamp(FOLDER/"forest.json")==PROTOCOL, "/protocol","changed study")
    return load(FOLDER/"forest.json")


def network_key(instance):
    """Conservative group: unaffected by opening fees or permutations of either axis."""
    p = dict(instance.parameters)
    m = p["m"]
    # Even ambiguous isomorphisms sharing these invariants stay on the same side.
    rows = sorted((d, sorted(p["rate"][j*m:(j+1)*m])) for j,d in enumerate(p["demand"]))
    columns = sorted((c, sorted(p["rate"][i::m])) for i,c in enumerate(p["capacity"]))
    return identity("facility-network",canonical([rows,columns]))


def development(folder,spec):
    require(stamp(FOLDER/"inputs.json")==DATA and stamp(FOLDER/"evaluation.json")==INPUTS,
            "/inputs","changed source digests")
    digests = {"cap41":MANIFEST["sha256"],**load(FOLDER/"inputs.json"),**load(FOLDER/"evaluation.json")}
    require(set(digests)==set(spec["training"]),"/inputs","development roster")
    cases = {}
    for name in spec["training"]:
        raw = (folder/(name+".txt")).read_bytes()
        require(sha256(raw).hexdigest()==digests[name],"/data/"+name,"input digest")
        cases[name] = raw
    return cases


def candidates(spec):
    plans = [dict(kind="single",rule=k) for k in spec["directions"]]
    plans += [dict(kind="continue",patience=k) for k in spec["patience"]]
    for mode in spec["two_tree_modes"]:
        roots = 1 if mode=="shared" else 2
        plans.extend(dict(kind=mode,first=i) for i in range((spec["flow_nodes"]-roots)//2+1))
    return plans


def projected(plan,cap,base):
    """Reuse exact deterministic prefixes for scoring only. No held-out cache discount."""
    jobs = schedule(plan,cap)
    if plan["kind"]=="continue":
        run_id = "continue"+str(plan["patience"])
        rows = [base[run_id][-1]]
    else:
        rows = [base[rule][min(n,len(base[rule])-1)] for rule,n in jobs]
    lower,upper = max(r[0] for r in rows), min(r[1] for r in rows)
    checks = sum(r[2] for r in rows)
    work = checks-int(plan["kind"]=="shared")
    require(0 <= lower <= upper and 0 < work <= cap,"/projection","invalid checkpoint")
    return lower,upper,work,checks


def score(spec,groups,curves):
    require(list(curves)==spec["training"] and set(groups)==set(curves),"/roster","incomplete scores")
    ranking = []
    for i,plan in enumerate(candidates(spec)):
        opt = twice = work = checks = 0
        gaps = defaultdict(list)
        for name,base in curves.items():
            lo,hi,n,k = projected(plan,spec["flow_nodes"],base)
            opt += lo==hi
            twice += hi<=2*lo
            gaps[groups[name]].append((hi-lo)/hi if hi else Fraction(0))
            work += n
            checks += k
        loss = sum(sum(g)/len(g) for g in gaps.values())
        ranking.append(dict(index=i,plan=plan,optimal=opt,twice=twice,loss=canonical(loss),
                            work=work,checks=checks))
    def key(r):
        return -r["optimal"],-r["twice"],cost(r["loss"]),r["work"],r["checks"],r["index"]
    selected = min(ranking,key=key)
    winners = {mode:min((r for r in ranking if r["plan"]["kind"]==mode),key=key)["index"]
               for mode in ("single","restart","shared","continue")}
    return dict(groups=groups,ranking=ranking,best=winners,selected=selected["index"])


def train(spec,cases,saved=None):
    require(list(cases)==spec["training"],"/roster","wrong development set")
    if saved is not None:
        require(type(saved) is dict and type(saved.get("trials")) is dict
                and set(saved["trials"])==set(cases),"/trials","missing development case")
    groups,curves,trials = {},{},{}
    work = checks = 0
    direct = {p.get("rule") or ("continue"+str(p["patience"])):p for p in candidates(spec)
              if p["kind"] in ("single","continue")}
    for name,raw in cases.items():
        groups[name] = network_key(parse(raw))
        trials[name],curves[name] = {},{}
        if saved is not None:
            previous = saved["trials"][name]
            require(type(previous) is dict and set(previous)==set(direct) and
                    all(type(r) is dict for r in previous.values()),"/trials/"+name,"missing run")
        for key,plan in direct.items():
            report = run(raw,plan,spec["flow_nodes"],saved=None if saved is None else previous[key])
            tree = next(iter(report["trees"].values()))
            curves[name][key] = prefixes(tree)
            trials[name][key] = report
            work += report["merge"]["usage"]["work"]
            checks += report["merge"]["usage"]["checks"]
        a,b = [trials[name][rule] for rule in spec["directions"]]
        compare(a["pool"][0],b["pool"][0],"/shared/root")
    result = dict(trials=trials,decision=score(spec,groups,curves),actual=dict(work=work,checks=checks))
    if saved is not None:
        compare(saved,result,"/training")
    return result


def selection(folder,saved=None):
    before = verify(expect=PIN)
    require(before["status"]=="unchanged","/source","frozen core changed")
    spec = protocol()
    sources = {k:stamp(ROOT/"tests/p7"/(k+".py")) for k in
               ("forest_selection","facility_forest","facility","facility_selection","bounds","branch_cover")}
    if saved is not None:
        require(type(saved) is dict and type(saved.get("training")) is dict,
                "/archive","expected training reports")
    result = train(spec,development(folder,spec),None if saved is None else saved["training"])
    proof = dict(protocol=PROTOCOL,sources=sources,decision=result["decision"],actual=result["actual"],
                 evidence=identity("forest-training",result["trials"]))
    archive = dict(training=result,proof=proof,id=identity("forest-selection",proof))
    require(before["current"]==verify(expect=PIN)["current"],"/source","source drift")
    if saved is not None:
        compare(saved,archive,"/archive")
    return archive


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("--replay",type=Path)
    args = parser.parse_args()
    try:
        saved = load(args.replay) if args.replay else None
        require(not args.replay or type(saved) is dict,"/archive","missing training archive")
        print(json.dumps(selection(args.folder,saved),sort_keys=True,separators=(",",":")))
    except (ValueError,OSError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
