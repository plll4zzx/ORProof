"""Persist guided, public calibration trials and their independent cold builds."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from time import perf_counter

from orproof import packing
from orproof.packing_search import encoded, write
from tests.p7 import price_obligations as po
from tests.test_p7_price_obligations import controls, goal, witness


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    entries = []
    for name,raw,z,program,proof in controls():
        target = goal(raw,"optimal",z)
        leaf = "part1" if name=="choose" else "part0"
        invalid = deepcopy(proof)
        invalid[leaf]["numerator"] += 1
        omitted = {k:v for k,v in proof.items() if k!=leaf}
        wrong = deepcopy(program)
        wrong["parts"][int(leaf[-1])]["bound"] += 1
        trial = [
            ("reference",target,program,proof,None,"given derivation","accepted",None),
            ("wrong",target,wrong,proof,None,"injected stronger local bound","invalid_witness",leaf),
            ("missing",target,program,omitted,None,"withheld local certificate","open",leaf),
            ("incorrect",target,program,invalid,None,"injected numerator error","invalid_witness",leaf),
            ("repair",target,program,proof,"incorrect","restore correct numerator","accepted",None)]
        if name=="choose":
            restricted = dict(program,point=[1,0])
            bad = deepcopy(restricted)
            bad["parts"][1]["bound"] = 0
            local = dict(proof,part1=witness([],0),globalBound=witness([[1,5]],5,[1,1]))
            trial += [
                ("restricted",goal(raw,"upper",5),restricted,{},None,"restricted point","accepted",None),
                ("overclaim",goal(raw,"lower",5),bad,local,None,"use restricted minimum globally",
                 "invalid_witness","part1"),
                ("counterexample",goal(raw,"upper",2),program,{},None,"given cheaper point","accepted",None)]
        if name=="cover":
            split = deepcopy(program)
            split["parts"][0]["split"] = [[1,1]]
            left = dict(witness([[0,1],[2,1]],2),multiplier=1)
            right = dict(witness([[1,1]],2),multiplier=1)
            one = dict(part0Left=left,globalBound=proof["globalBound"])
            trial += [
                ("omitted",target,split,one,None,"missing complement","open","part0Right"),
                ("swapped",target,split,dict(one,part0Right=left),None,"copied left certificate",
                 "invalid_witness","part0Right"),
                ("covered",target,split,dict(one,part0Right=right),"swapped","use complement",
                 "accepted",None)]
        ids = {}
        for label,g,p,w,parent,reason,expected,where in trial:
            path = out/name/label
            result = po.audit(raw,g,p,w,path,parent=ids.get(parent))
            ids[label] = result["request"]
            event = dict(model=name,label=label,reason=reason,expected=expected,where=where,
                         request=result["request"],program=packing.digest(encoded(p)),
                         parent=result["parent"],status=result["status"],seconds=result["seconds"],
                         first_failure=result.get("first_failure"),missing=result["missing"])
            entries.append(event)
            with (out/"trials.jsonl").open("a",encoding="utf8") as f:
                print(json.dumps(event),file=f)
            actual = result.get("first_failure") if expected!="open" else next(iter(result["missing"]),None)
            if result["status"]!=expected or actual!=where:
                raise ValueError(f"unexpected result for {name}/{label}")
        path = out/name/"repair"
        cold = po.replay(path,out/name/"cold",ids["repair"])
        repaired = json.loads((path/"report.json").read_bytes())
        if (cold["status"]!="accepted" or cold["request"]!=ids["repair"] or
                any(cold[key]!=repaired[key]
                    for key in ("source","axioms","obligations"))):
            raise ValueError("cold build mismatch")
    doc = dict(scope="guided_public_calibration",inputs="given_proofs_and_injected_errors",
               trials=len(entries),cold_repairs=3,trace=packing.digest((out/"trials.jsonl").read_bytes()),
               autonomous_design="untested",program_correspondence="open",feedback_effect="untested")
    write(out/"summary.json",encoded(doc))
    return doc


def compare_recovery(out):
    """Hold local observations fixed while changing the set of columns reopened."""
    import highspy
    from orproof import packing_proposal, packing_search as ps
    from tests.p7 import pricing_recovery as recovery
    out.mkdir(parents=True,exist_ok=False)
    seed = 17
    starts = {"choose":[1,0],"assignment":[1,0,0,1,0,0,1]}
    settings = dict(scope="guided_support_ablation",seed=seed,starts=starts,threads=1,
                    highs=highspy.Highs().version(),recovery_seconds=10,
                    program=packing.digest(Path(recovery.__file__).read_bytes()),
                    program_correspondence="open",feedback_effect="untested")
    write(out/"settings.json",encoded(settings))
    results = {}
    for name,raw,z,program,witnesses in controls():
        if name not in starts:
            continue
        x = starts[name]
        data = packing_proposal.parse(raw)
        obj, = [r for r,k in data[0].items() if k=="N"]
        initial = ps.exact_cost(data,x,obj)
        history = []
        dual = ps.lower(raw,data,"rows",seed,perf_counter()+10,0,0,0,history.append)
        free = recovery.priced_support(data,x,dual,100,seed,perf_counter()+10,4.0,history.append)
        write(out/(name+".json"),encoded(dict(dual=dual,history=history)))
        results[name] = {}
        parent = None
        for method,cols in [("priced",free),("expanded",recovery.expand_links(data,free)),
                            ("direct",list(range(len(x))))]:
            events = []
            start = perf_counter()
            y,v = recovery.recover(data,x,cols,seed,start+settings["recovery_seconds"],events.append)
            elapsed = perf_counter()-start
            path = out/name/method
            reason = "reopen alternatives on the same equalities" if method=="expanded" else None
            candidate = dict(point=y,parts=program["parts"] if v==z else [])
            if v<initial:
                candidate["exchange"] = dict(old=x,free=cols,local=[y[j] for j in cols],before=initial)
            report = po.audit(raw,goal(raw,"optimal" if v==z else "upper",v),candidate,
                              witnesses if v==z else {},path,parent=parent if reason else None)
            write(path/"search.json",encoded(dict(events=events,columns=cols,reason=reason,seconds=elapsed)))
            if report["status"]!="accepted":
                raise ValueError("unverified recovered point")
            if method=="priced":
                parent = report["request"]
            if method=="expanded":
                cold = po.replay(path,out/name/"cold",report["request"])
                if cold["status"]!="accepted" or cold["source"]!=report["source"]:
                    raise ValueError("unverified cold replay")
            results[name][method] = dict(columns=len(cols),upper=v,request=report["request"])
    write(out/"summary.json",encoded(results))
    return results


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--compare-recovery",action="store_true")
    args = p.parse_args()
    print((compare_recovery if args.compare_recovery else run)(args.out))
