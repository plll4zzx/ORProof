"""Development comparison of generated folds and decompositions. Not independent acceptance."""
import argparse
from hashlib import sha256
from pathlib import Path
from secrets import token_hex
from subprocess import TimeoutExpired
from time import perf_counter_ns as clock

from core.math import identity
from formal import kernel
from tests.p7 import m411 as lab, m411_study as prior, m412 as baseline
from tests.p7 import m412_native as native, m413 as search, m413_infer, m413_integer
from tests.p7.m4_close import inventory
from tests.p7.research_matrix import check, save

SCHEMA = "orproof.fold.study.v1"


def trial(model, ratio, plan, engine, invariant, out):
    out.mkdir()
    src = search.program(plan)
    (out/"algorithm.orp").write_text(src,encoding="utf8")
    (out/"program.c").write_text(engine.source,encoding="utf8")
    row = dict(plan=plan,program=engine.policy[0].id,source=kernel.digest(src),
               native_source=engine.digest,attempts=[],status="open")
    try:
        grouped = search.regroup(model,plan["cap"])
        save(out/"grouped.json",grouped)
        row["grouped"] = identity(SCHEMA,grouped)
        run = native.execute(grouped,engine)
        save(out/"native.json",run)
        replay = native.reference(engine,run)
        save(out/"replay.json",replay)
        sizes = {s["name"]:len(s["rows"]) for s in grouped["scenarios"]}
        final = run["history"][-1]
        row.update(native=identity(SCHEMA,run),replay=identity(SCHEMA,replay),moves=run["moves"],
                   rows=sum(sizes[n] for h in run["history"] for n in h["active"]),
                   calls=len(run["history"])-1,steps=run["steps"],cost=final["cost"],
                   total_ns=run["total_ns"],runtime_ns=run["runtime_ns"])
        for method in ("omega","grind"):
            code,names = lab.generate(grouped,ratio,plan["score"],run["history"],replay,
                                      method=method,algorithm=src)
            for text,more in (search.transfer(model,ratio,final["point"]),
                              m413_infer.emit(plan,invariant["clauses"],run["history"],run["moves"][1:])):
                code += text
                names.extend(more)
            (out/f"{method}.lean").write_text(code,encoding="utf8")
            attempt = dict(method=method,proof=kernel.digest(code),names=names,status="timeout")
            row["attempts"].append(attempt)
            start = clock()
            status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
            attempt.update(status=status,axioms=axioms,ns=clock()-start)
            (out/f"{method}.log").write_text(log,encoding="utf8")
            row["status"] = status
            if status!="open" or "omega could not prove the goal" not in log:
                break
    except (ValueError,TimeoutExpired) as exc:
        row.update(status="timeout" if isinstance(exc,TimeoutExpired) else "open",reason=str(exc))
    save(out/"report.json",row)
    return row


def research(out, seed):
    raws = list(prior.m4_discovery.training())
    models = [lab.m4_symbolic.parse(r)[0] for r in raws]
    start = clock()
    population = search.train(models)
    base = dict(lanes=1,nested=False,score=1,offset=2,cap=0)
    best = population[0]["plan"]
    # Factorial ablation separates the partition from the generated loop.
    plans = dict(base=base,loop=dict(best,cap=0),partition=dict(base,cap=best["cap"]),joint=best)
    arms = {k:dict(plan=v,invariant=m413_infer.discover(v)) for k,v in plans.items()}
    engines = {k:native.Native(search.program(v)) for k,v in plans.items()}
    design = dict(training=[sha256(r).hexdigest() for r in raws],population=population,
                  arms=arms,search_ns=clock()-start)
    save(out/"search.json",design)
    seed = token_hex(16) if seed is None else seed
    tasks = [(f"sample{i}",prior.m4_discovery.grouped(seed,i)) for i in range(4)]
    tasks += [(f"wide{n}",lab.encode(dict(model=prior.coupled(n),ratio=1))) for n in (12,32,64)]
    pins = {key:sha256(raw).hexdigest() for key,raw in tasks}
    save(out/"draw.json",dict(seed=seed,inputs=pins,design=identity(SCHEMA,design)))
    seen = set(prior.m4_challenge.policy()["training"]) | {lab.ctl.family(m) for m in models}
    results = {}
    accepted = expected = 0
    for key,raw in tasks:
        (out/(key+".json")).write_bytes(raw)
        compare = ("base","joint") if key.startswith("wide") else tuple(plans)
        expected += len(compare)
        records = results[key] = {}
        try:
            model,ratio,_ = lab.ctl.admit(raw,pins[key],seen)
        except ValueError as e:
            records.update(rejected=str(e))
            continue
        for k in compare:
            row = trial(model,ratio,plans[k],engines[k],arms[k]["invariant"],out/f"{key}-{k}")
            accepted += row["status"]=="accepted"
            records[k] = {field:row.get(field) for field in ("status","cost","calls","rows","steps")}
            records[k]["receipt"] = identity(SCHEMA,row)
            print(key,k,row["status"],row.get("calls"),row.get("rows"),flush=True)
    return dict(seed=seed,inputs=pins,design=identity(SCHEMA,design),arms=arms,results=results,
                expected=expected,accepted=accepted)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--seed")
    parser.add_argument("--batch",type=Path)
    parser.add_argument("--pilot",type=Path)
    args = parser.parse_args()
    if bool(args.batch)!=bool(args.pilot):
        parser.error("provide both MIPLIB paths")
    out = args.output
    out.mkdir(parents=True)
    report = dict(schema=SCHEMA,inventory=inventory(),lean=prior.m4_challenge.build(),
                  classification="development",acceptance="open",replay=args.seed is not None)
    save(out/"version.json",report)
    folds = report["folds"] = research(out,args.seed)
    ok = folds["accepted"]==folds["expected"]
    if args.batch:
        kernel.lake(kernel.ROOT,"build","ORProof.BranchBound","ORProof.Mps").check_returncode()
        data = report["miplib"] = baseline.real(out,args.batch,args.pilot,
                                               improve=m413_integer.improve,splits=24)
        ok &= data["control"]["status"]=="accepted" and all(
            r["status"]=="accepted" and r["scope"]=="all_original_feasible" for r in data["results"].values())
    check(report["inventory"]==inventory(),"inventory drift")
    save(out/"report.json",report)
    print(identity(SCHEMA,report))
    return 0 if ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
