"""Compare every action on a separate sweep. Re-prove the worst observed choice."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path

from core.math import identity, load
from tests.p7 import m413 as fold, m413_infer, m413_study, m414_select as select
from tests.p7.m414_study import SCHEMA, advise, inventory, lab, native, prior
from tests.p7.research_matrix import check, save


def draw(design):
    seen = {r["family"] for r in design["records"]}
    rows = []
    for n,g,a in product((10,20),(1,3,9),range(1,10)):
        model = select.demands(f"m414-sweep/{n}/{g}/{a}",n,9,a,g,overlap=True)
        key = lab.ctl.family(model)
        check(key not in seen,"prior exposure")
        seen.add(key)
        rows.append(dict(model=model,decision=advise(design,model)))
    return rows


def survey(rows,plans):
    engines = {k:native.Native(fold.program(p)) for k,p in plans.items()}
    trials = []
    for row in rows:
        cache,records = {},{}
        for k,plan in plans.items():
            try:
                records[k] = select.measure(row["model"],plan,engines[k],cache)
            except ValueError as e:
                records[k] = dict(error=str(e))
        trials.append(records)
    return trials


def diagnose(rows,trials):
    totals,regrets,failures = Counter(),[],[]
    for i,(row,records) in enumerate(zip(rows,trials,strict=True)):
        if any("error" in v for v in records.values()) or len({v["cost"] for v in records.values()})!=1:
            failures.append(i)
            continue
        work = {k:select.work(v) for k,v in records.items()}
        chosen = row["decision"]["action"]
        best = min(work,key=work.get)
        delta = work[chosen]-work[best]
        totals.update(work)
        totals.update(chosen=work[chosen],best=work[best],tied=int(delta==0))
        regrets.append(dict(index=i,chosen=chosen,best=best,regret=delta))
    worst = max(regrets,key=lambda r:r["regret"],default=None)
    return dict(failures=failures,totals=dict(totals),regrets=regrets,worst=worst)


def reprove(model, plans, worst, out):
    records = {}
    for key in ("chosen","best"):
        plan = plans[worst[key]]
        engine = native.Native(fold.program(plan))
        row = m413_study.trial(model,1,plan,engine,m413_infer.discover(plan),out/key)
        records[key] = dict(status=row["status"],cost=row.get("cost"),receipt=identity(SCHEMA,row),
                            work=select.work(row) if row["status"]=="accepted" else None)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--design",type=Path,required=True)
    parser.add_argument("--digest",required=True)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    design = load(args.design)
    check(identity(SCHEMA,design)==args.digest,"design mismatch")
    plans = select.candidates(list(select.training()))
    check(plans==design["plans"],"candidate drift")
    out = args.output
    out.mkdir(parents=True)
    report = dict(schema="orproof.selector.diagnostic.v1",classification="development",
                  inventory=inventory(),design=args.digest,lean=prior.m4_challenge.build())
    rows = draw(design)
    save(out/"predictions.json",rows)
    report["predictions"] = identity(SCHEMA,rows)
    trials = survey(rows,plans)
    save(out/"trials.json",trials)
    report["observations"] = identity(SCHEMA,trials)
    report.update(diagnose(rows,trials))
    worst = report["worst"]
    ok = not report["failures"]
    if worst and worst["regret"]:
        proofs = report["reproof"] = reprove(rows[worst["index"]]["model"],plans,worst,out)
        a,b = proofs["chosen"],proofs["best"]
        ok &= (a["status"]==b["status"]=="accepted" and a["cost"]==b["cost"] and
               a["work"]-b["work"]==worst["regret"])
    check(inventory()==report["inventory"],"inventory drift")
    check(identity(SCHEMA,load(out/"predictions.json"))==report["predictions"],"decision drift")
    save(out/"report.json",report)
    print(report["totals"],worst,report.get("reproof"))
    print(identity(report["schema"],report))
    return 0 if ok else 2


if __name__=="__main__":
    raise SystemExit(main())
