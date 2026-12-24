"""Native sessions and exact integer bounds. Development experiments only."""
import argparse
from hashlib import sha256
from pathlib import Path
from secrets import token_hex
from subprocess import TimeoutExpired
from time import perf_counter_ns as clock

from core.math import identity, load
from formal import kernel
from tests.p7 import m411 as lab, m411_study as prior, m412_bounds as bounds
from tests.p7 import m412_native as runtime, m412_search as search
from tests.p7 import miplib, sparse_fixed as sf
from tests.p7.m4_close import inventory
from tests.p7.research_matrix import check, save

SCHEMA = "orproof.native.study.v1"


def benchmark(native, run, calls, repeats=7):
    """Same frames, compiled policy and choices. No solver, compilation or replay in timers."""
    width = run["frames"][0]["n"]
    program, task = native.policy
    instances = [task.contract.problem.bind(call["data"]) for call in calls]
    samples = [[],[]]
    for i in range(repeats):
        for mode in (i%2,1-i%2):
            start = clock()
            if mode:
                state = native.session(width)
                actions = [state.send(None)]+[state.send(frame) for frame in run["frames"]]
            else:
                actions = [lab.ctl.run(program,task,case)["output"]["point"]["move"] for case in instances]
            samples[mode].append(clock()-start)
            check(actions == run["moves"], "different actions")
    return dict(prefix_ns=samples[0], native_ns=samples[1], prefix_steps=sum(
        len(c["record"]["trace"]) for c in calls), native_steps=run["steps"])


def trial(model, ratio, tree, native, out):
    out.mkdir()
    src = search.compile_term(tree)[0]
    (out/"algorithm.orp").write_text(src,encoding="utf8")
    (out/"program.c").write_text(native.source,encoding="utf8")
    row = dict(program=native.policy[0].id, executable_source=native.digest, score=tree,
               lemma=search.derive(tree), attempts=[], model=identity(SCHEMA,model))
    try:
        run = runtime.execute(model,native)
        save(out/"native.json",run)
        started = clock()
        calls = runtime.reference(native,run)
        row.update(reference_ns=clock()-started, actions=run["moves"], cost=run["history"][-1]["cost"],
                   native=identity(SCHEMA,run), reference=identity(SCHEMA,calls))
        save(out/"replay.json",calls)
        row.update(benchmark=benchmark(native,run,calls))
        for method in ("omega","grind"):
            code,names = lab.generate(model,ratio,tree,run["history"],calls,method=method)
            (out/f"{method}.lean").write_text(code,encoding="utf8")
            attempt = dict(method=method,proof=kernel.digest(code),names=names,status="timeout")
            row["attempts"].append(attempt)
            started = clock()
            status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
            attempt.update(status=status,axioms=axioms,ns=clock()-started)
            (out/f"{method}.log").write_text(log,encoding="utf8")
            row["status"] = status
            if status!="open" or "omega could not prove the goal" not in log:
                break
    except (ValueError, TimeoutExpired) as exc:
        row.update(status="timeout" if isinstance(exc,TimeoutExpired) else "open",reason=str(exc))
    save(out/"report.json",row)
    return row


def discovery(out, seed):
    inputs = list(prior.m4_discovery.training())
    models = [lab.m4_symbolic.parse(r)[0] for r in inputs]
    started = clock()
    population = search.search(models)
    elapsed = clock()-started
    base = next(p for p in population if p["tree"]["term"]=="g")
    def trace(item):
        return [r.get("moves") for r in item["rows"]]
    new = next(p for p in population if not p["failed"] and p["operations"] and trace(p)!=trace(base))
    arms = dict(base=base["tree"],candidate=new["tree"])
    native = {k:runtime.Native(search.compile_term(t)[0]) for k,t in arms.items()}
    save(out/"search.json",dict(training=[sha256(r).hexdigest() for r in inputs],
                                population=population, search_ns=elapsed,arms=arms,
                                compile_ns={k:v.compile_ns for k,v in native.items()}))
    seed = seed if seed is not None else token_hex(16)
    tasks = [(f"sample{i}",prior.m4_discovery.grouped(seed,i)) for i in range(4)]
    tasks += [(f"wide{n}",lab.encode(dict(model=prior.coupled(n),ratio=1))) for n in (12,32,64)]
    pins = {key:sha256(raw).hexdigest() for key,raw in tasks}
    save(out/"draw.json",dict(seed=seed,inputs=pins))
    results = {}
    seen = set(prior.m4_challenge.policy()["training"]) | {lab.ctl.family(m) for m in models}
    for key,raw in tasks:
        (out/(key+".json")).write_bytes(raw)
        row = results[key] = {}
        try:
            model,ratio,_ = lab.ctl.admit(raw,pins[key],seen)
        except ValueError as exc:
            row.update(rejected=str(exc))
            continue
        for arm,t in arms.items():
            receipt = trial(model,ratio,t,native[arm],out/f"{key}-{arm}")
            row[arm] = dict(status=receipt["status"],receipt=identity(SCHEMA,receipt),
                            moves=receipt.get("actions"),cost=receipt.get("cost"))
            print(key,arm,row[arm]["status"],row[arm]["moves"],flush=True)
    return dict(seed=seed,results=results,arms=arms,exposure=sorted(seen),
                expected=2*len(tasks),accepted=sum(row.get(k,{}).get("status")=="accepted"
                                                   for row in results.values() for k in arms))


def batch_bounds(out, batch, *, improve=None, fallback=bounds.incidence):
    cases, excluded = sf.batch(batch)
    proposals = load(miplib.DATA/"implied-box.json")
    check(cases.keys()==proposals.keys(),"sparse scope changed")
    results = {}
    for entry,meta in miplib.inputs(batch):
        raw = miplib.unpack(batch,meta)
        key = entry["name"]
        folder = out/key
        folder.mkdir()
        try:
            if key in cases:
                p,proposal = cases[key],proposals[key]
                if improve is None:
                    cert = bounds.dual(sf.reify(sf.compile_task(p,proposal)))
                    save(folder/"prices.json",cert)
                    row = bounds.sparse(p,proposal,cert,folder)
                else:
                    row = improve(p,proposal,folder)
            else:
                row = fallback(raw,folder)
        except (ValueError,TimeoutExpired) as e:
            row = dict(status="unresolved",source=miplib.fingerprint(raw),reason=str(e))
        save(folder/"report.json",row)
        results[key] = {k:v for k,v in row.items() if k not in ("names","axioms")}
        print(key,row["status"],row.get("lower"),row.get("upper"),flush=True)
    return results,excluded


def real(out, batch, pilot, *, improve=None, splits=12):
    results,excluded = batch_bounds(out,batch,improve=improve)
    raw,_ = miplib.registered(miplib.read_file(pilot))
    model = miplib.parse(raw)
    folder = out/"p0033"
    folder.mkdir()
    controller = runtime.Native(lab.SESSION.read_text())
    run = runtime.execute(model,controller)
    save(folder/"native.json",run)
    runtime.reference(controller,run)
    last = run["history"][-1]
    tree = bounds.split_prices(model,last["cost"],limit=splits)
    save(folder/"tree.json",tree)
    pilot_result = bounds.binary(raw,last["point"],last["cost"],tree,folder)
    save(folder/"report.json",pilot_result)
    print("p0033",pilot_result["status"],pilot_result["lower"],pilot_result["upper"],flush=True)
    return dict(registration=miplib.REGISTRATION,original_exclusions=excluded,results=results,
                control={k:v for k,v in pilot_result.items() if k not in ("names","axioms")})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--seed")
    parser.add_argument("--batch",type=Path)
    parser.add_argument("--pilot",type=Path)
    args = parser.parse_args()
    if bool(args.batch)!=bool(args.pilot):
        parser.error("provide both MIPLIB paths")
    out = args.output
    out.mkdir(parents=True)
    version = inventory()
    toolchain = prior.m4_challenge.build()
    kernel.lake(kernel.ROOT,"build","ORProof.BranchBound","ORProof.Mps").check_returncode()
    report = dict(schema=SCHEMA,inventory=version,lean=toolchain,acceptance="open",
                  replay=args.seed is not None,classification="development")
    save(out/"version.json",report)
    report["native"] = discovery(out,args.seed)
    ok = report["native"]["accepted"]==report["native"]["expected"]
    if args.batch:
        data = report["miplib"] = real(out,args.batch,args.pilot)
        ok &= data["control"]["status"]=="accepted" and all(
            r["status"]=="accepted" and r["scope"]=="all_original_feasible" for r in data["results"].values())
    check(version==inventory(),"inventory drift")
    save(out/"report.json",report)
    print(identity(SCHEMA,report))
    return 0 if ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
