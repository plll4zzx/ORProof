"""Repeatable development study. Never assigns independent acceptance."""
import argparse
from hashlib import sha256
from pathlib import Path
from secrets import token_hex

from core.math import identity, load
from formal import kernel
from tests.p7 import m411, m411_search as search, m4_discovery, m4_challenge
from tests.p7 import miplib, sparse_fixed as sf
from tests.p7.m4_close import inventory, dense
from tests.p7.research_matrix import check, save


def coupled(n):
    """Three groups share expensive columns. The first lower bound is half-integral."""
    m = dense(n)
    scenarios = []
    for i, rhs in enumerate((17, 15, 9)):
        a = [2 if i == j == 0 else int(i == j) for j in range(3)]
        a += [1+(i+j)%4 for j in range(3,n)]
        scenarios.append(dict(name=f"s{i}", rows=[dict(rule="d", coefficients=a, sense="ge", rhs=rhs)]))
    return dict(m, objective=[1,3,5,*range(100,97+n)], scenarios=scenarios)


def original(p, proposal, point, out):
    """Reuse the frozen sparse projection and its correspondence proof for a fresh point."""
    code, names, facts = sf.emit(p, proposal)
    libs = [(sf.box.ROOT/f"library/p7/{k}.lean").read_text(encoding="utf8")
            for k in (*sf.box.LIBS, "SparseFixed")]
    names += ["freshPoint", "freshAllowed"]
    code += [f"def fresh : List Nat := {point[1:]}",
             f"theorem freshPoint : pack fresh = {point} := by decide +kernel",
             "theorem freshAllowed : allowed original (vec 1 fresh) :=",
             "  (originalRows fresh).mp (by decide +kernel)"]
    source = "\n".join(["import Lean", "import ORProof.Semantics", *libs, *code]+[
        f"run_cmd ORProof.audit `{name}" for name in names])+"\n"
    (out/"original.lean").write_text(source, encoding="utf8")
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    (out/"original.log").write_text(log, encoding="utf8")
    return dict(source=facts["source"], exported=facts["exported"], status=status,
                proof=kernel.digest(source), axioms=axioms)


def real(directory, pilot, tree, out):
    rows = {}
    cases, rejected = sf.batch(directory)
    proposals = load(miplib.DATA/"implied-box.json")
    check(cases.keys() == proposals.keys(), "unsupported profile drift")
    for name, p in cases.items():
        model = sf.reify(sf.compile_task(p, proposals[name]))
        target = out/name
        result = m411.trial(model, None, tree, target, budget_ms=30000)
        row = dict(session=result["status"], source=p.source, n=p.n)
        if result["status"] == "accepted":
            proof = original(p, proposals[name], result["point"], target)
            save(target/"original.json", proof)
            row.update(original=proof["status"], value=[result["cost"],p.cost[0]])
        rows[name] = row
        print(name,row,flush=True)
    raw, _ = miplib.registered(miplib.read_file(pilot))
    model = miplib.parse(raw)
    target = out/"p0033"
    result = m411.trial(model, None, tree, target, budget_ms=30000)
    row = dict(session=result["status"], source=miplib.fingerprint(raw), n=len(model["variables"]))
    if result["status"] == "accepted":
        receipt = miplib.certify(raw, witness=dict(point=result["point"], value=result["cost"]))
        save(target/"original.json", receipt)
        row.update(original="accepted", value=[result["cost"],1])
    print("p0033",row,flush=True)
    return dict(registration=miplib.REGISTRATION, sample=rows, excluded=rejected, control=row)


def study(out, seed=None, batch=None, pilot=None):
    out.mkdir(parents=True)
    version = inventory()
    lean = m4_challenge.build()
    kernel.lake(kernel.ROOT,"build","ORProof.SymbolicMap").check_returncode()
    inputs = list(m4_discovery.training())
    models = [m411.m4_symbolic.parse(r)[0] for r in inputs]
    population = search.grow(models)
    baseline = next(r for r in population if r["tree"] == 1)
    # Preserve the best structurally different policy with a different training trace.
    new = next(r for r in population if isinstance(r["tree"],tuple) and
               r["moves"] != baseline["moves"] and None not in r["edits"])
    arms = dict(base=baseline["tree"], candidate=new["tree"])
    plan = dict(inventory=version, lean=lean, arms=arms, training=[sha256(r).hexdigest() for r in inputs],
                population=population, lemmas={k:search.learn(t) for k,t in arms.items()},
                sizes=[12,32,64], holdout=4, miplib=batch is not None, replay=seed is not None)
    save(out/"plan.json",plan)
    seed = seed if seed is not None else token_hex(16)
    tasks = [(f"new{i}",m4_discovery.grouped(seed,i)) for i in range(plan["holdout"])]
    tasks += [(f"wide{n}",m411.encode(dict(model=coupled(n),ratio=1))) for n in plan["sizes"]]
    pins = {key:sha256(raw).hexdigest() for key,raw in tasks}
    report = dict(plan=identity(m411.SCHEMA,plan), seed=seed, inputs=pins, classification="development",
                  acceptance="open", results={})
    save(out/"draw.json",report)
    seen = set(m4_challenge.policy()["training"]) | {m411.ctl.family(m) for m in models}
    for key, raw in tasks:
        (out/f"{key}.json").write_bytes(raw)
        row = report["results"][key] = {}
        try:
            model, ratio, _ = m411.ctl.admit(raw, pins[key], seen)
        except ValueError as exc:
            row.update(rejected=str(exc))
            continue
        for arm,tree in arms.items():
            result = m411.trial(model,ratio,tree,out/f"{key}-{arm}")
            row[arm] = dict(receipt=identity(m411.SCHEMA,result), status=result["status"],
                            moves=result.get("moves"), cost=result.get("cost"))
            print(key,arm,result["status"],result.get("moves"),flush=True)
    report.update(exposure=sorted(seen))
    if batch is not None:
        report["miplib"] = real(batch,pilot,new["tree"],out)
    check(version == inventory(), "inventory changed")
    save(out/"report.json",report)
    print(identity(m411.SCHEMA,report))
    ok = all(row.get(k,{}).get("status") == "accepted" for row in report["results"].values() for k in arms)
    if batch is not None:
        data = report["miplib"]
        ok &= not data["excluded"]
        ok &= all(r.get("original") == "accepted" for r in [data["control"],*data["sample"].values()])
    return ok


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seed")
    parser.add_argument("--batch",type=Path)
    parser.add_argument("--pilot",type=Path)
    args = parser.parse_args()
    if bool(args.batch) != bool(args.pilot):
        parser.error("provide both registered MIPLIB paths")
    raise SystemExit(0 if study(args.output,args.seed,args.batch,args.pilot) else 2)
