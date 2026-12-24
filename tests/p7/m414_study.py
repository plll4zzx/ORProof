"""Freeze the selector before drawing tasks. No test outcomes may change its advice."""
import argparse
from hashlib import sha256
from pathlib import Path
from secrets import token_hex
from time import perf_counter_ns

from core.math import identity, load
from formal import kernel
from tests.p7 import m411 as lab, m411_study as prior, m412 as baseline, m412_native as native
from tests.p7 import m413 as fold, m413_infer, m413_integer, m413_mps as pilot, m413_study
from tests.p7 import m414_select as select, m414_mixed as mixed, miplib
from tests.p7.m4_close import inventory
from tests.p7.research_matrix import check, save

SCHEMA = "orproof.applicability.study.v1"


def draws(seed):
    yield "grouped",prior.m4_discovery.grouped(seed,0)
    # Held-out tasks couple consecutive coordinates. Training demands are independent.
    shapes = [(8,1,4),(16,2,8),(12,3,4),(16,7,8),(8,8,1),(32,5,2)]
    for i,(n,active,group) in enumerate(shapes):
        model = select.demands(f"{seed}/{i}",n,8,active,group,overlap=True)
        yield f"window{i}",lab.encode(dict(model=model,ratio=1))


def advise(design, model):
    data = select.features(model)
    decision = select.choose(design["policy"],data)
    decision["features"] = data
    decision["arms"] = list(dict.fromkeys([decision["action"],"abandon","adopt",design["static"]]))
    return decision


def summarize(decision, records):
    if any(r["status"]!="accepted" for r in records.values()):
        return dict(status="unresolved")
    if len({r["cost"] for r in records.values()})!=1:
        return dict(status="different_costs")
    work = {k:select.work(r) for k,r in records.items()}
    chosen = work[decision["action"]]
    return dict(status="compared",work=work,chosen=chosen,regret=chosen-min(work.values()))


def mixed_or_projection(raw,out):
    cols,_,_ = mixed.sparse_rows.read(raw)
    if any(not marked for _,marked in cols.values()):
        return mixed.trial(raw,out)
    return baseline.bounds.incidence(raw,out)


def compare(out,seed,pilot_path):
    design = select.train()
    design["static"] = select.learn(design["records"],list(design["plans"]),depth=0)["action"]
    save(out/"design.json",design)
    stamp = identity(SCHEMA,design)
    seed = seed if seed is not None else token_hex(16)
    tasks = dict(draws(seed))
    if pilot_path:
        tasks["pilot"],_ = miplib.registered(miplib.read_file(pilot_path))
    seen = {r["family"] for r in design["records"]} | set(prior.m4_challenge.policy()["training"])
    decisions,inputs,results = {},{},{}
    for key,raw in tasks.items():
        pin = sha256(raw).hexdigest()
        (out/(key+(".mps" if key=="pilot" else ".json"))).write_bytes(raw)
        try:
            if key=="pilot":
                model,ratio = miplib.parse(raw),None
            else:
                model,ratio,_ = lab.ctl.admit(raw,pin,seen)
            inputs[key] = (model,ratio)
            decisions[key] = dict(advise(design,model),input=pin)
        except ValueError as e:
            decisions[key] = dict(rejected=str(e),input=pin)
    commitment = dict(seed=seed,design=stamp,decisions=decisions)
    save(out/"predictions.json",commitment)
    frozen = identity(SCHEMA,commitment)
    print("predictions",frozen,flush=True)
    engines = {}
    for key,decision in decisions.items():
        if "rejected" in decision:
            results[key] = dict(status="rejected")
            continue
        model,ratio = inputs[key]
        records = {}
        for arm in decision["arms"]:
            plan = design["plans"][arm]
            directory = out/f"{key}-{arm}"
            if key=="pilot":
                row = pilot.trial(tasks[key],plan,directory)
            else:
                if arm not in engines:
                    engines[arm] = native.Native(fold.program(plan))
                row = m413_study.trial(model,ratio,plan,engines[arm],m413_infer.discover(plan),directory)
            record = {k:row.get(k) for k in ("status","cost","calls","rows","steps")}
            record.update(receipt=identity(SCHEMA,row))
            records[arm] = record
            print(key,arm,row["status"],row.get("cost"),row.get("calls"),row.get("rows"),flush=True)
        results[key] = dict(summarize(decision,records),records=records)
    check(identity(SCHEMA,load(out/"design.json"))==stamp and identity(SCHEMA,design)==stamp,
          "training record changed")
    check(identity(SCHEMA,load(out/"predictions.json"))==frozen and identity(SCHEMA,commitment)==frozen,
          "prediction changed")
    return dict(commitment,predictions=frozen,results=results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--seed")
    parser.add_argument("--batch",type=Path)
    parser.add_argument("--pilot",type=Path)
    args = parser.parse_args()
    out = args.output
    out.mkdir(parents=True)
    start = perf_counter_ns()
    report = dict(schema=SCHEMA,inventory=inventory(),lean=prior.m4_challenge.build(),
                  classification="development",acceptance="open",replay=args.seed is not None)
    kernel.lake(kernel.ROOT,"build","ORProof.Mps","ORProof.SymbolicMap").check_returncode()
    save(out/"version.json",report)
    experiment = report["comparison"] = compare(out,args.seed,args.pilot)
    ok = all(row["status"]=="compared" for row in experiment["results"].values())
    if args.batch:
        results,excluded = baseline.batch_bounds(out,args.batch,improve=m413_integer.improve,
                                                fallback=mixed_or_projection)
        report["miplib"] = dict(registration=miplib.REGISTRATION,results=results,
                                integer_profile_exclusions=excluded)
        ok &= all(row["status"]=="accepted" and row["scope"] in
                  ("all_original_feasible","original_rational_mixed") for row in results.values())
    check(report["inventory"]==inventory(),"inventory drift")
    report["elapsed_ns"] = perf_counter_ns()-start
    save(out/"report.json",report)
    print(identity(SCHEMA,report))
    return 0 if ok else 2


if __name__=="__main__":
    raise SystemExit(main())
