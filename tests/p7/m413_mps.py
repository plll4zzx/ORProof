"""Transfer trained folds to a registered raw MPS, regenerating all evidence."""
import argparse
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import identity, load
from core.mps import fingerprint, translate
from formal import kernel, mps
from tests.p7 import m411 as lab, m412_native as native, m413 as search, m413_infer, miplib
from tests.p7.m413_study import SCHEMA, inventory, prior
from tests.p7.research_matrix import check, save


def certificate(raw, model, plan, run, calls):
    last = run["history"][-1]
    module,raw_names = mps.generate(raw,translate(raw),dict(point=last["point"],value=last["cost"]))
    # Keep the raw MPS literal intact. Qualify only declarations local to its namespace.
    def qualify(name):
        return name if name.startswith("ORProof.") else "RawTask."+name
    header,middle = module.split("\n",1)
    middle,marker,_ = middle.partition("\nrun_cmd ORProof.audit ")
    check(header=="import ORProof.Mps" and marker,"unexpected MPS declaration layout")
    names = [qualify(k) for k in raw_names]
    body,labels = lab.generate(model,None,plan["score"],run["history"],calls,
                               algorithm=search.program(plan))
    imports,transitions = body.split("\n",1)
    invariant = m413_infer.discover(plan)
    fold,actions = m413_infer.emit(plan,invariant["clauses"],run["history"],run["moves"][1:])
    code = "\n".join([imports,header,"namespace RawTask",middle,"end RawTask",
                      *[f"run_cmd ORProof.audit `{k}" for k in names],transitions,fold,"""
theorem sameDomainData : RawTask.original.variables = original.variables ∧
    RawTask.original.direction = original.direction ∧
    RawTask.original.guarantee = original.guarantee := by
  rw [RawTask.sameModel]
  exact ⟨rfl,rfl,rfl⟩
run_cmd ORProof.audit `sameDomainData
theorem transferred (p : Point) : safe RawTask.original p = safe original p ∧
    cost RawTask.original p = cost original p := by
  rw [RawTask.sameModel]
  constructor
  · simp only [safe, accepts, RawTask.projected, original, host0, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_assoc]
  · rfl
run_cmd ORProof.audit `transferred
"""])
    return code,names+labels+actions+["sameDomainData","transferred"]


def trial(raw, plan, out):
    out.mkdir()
    row = dict(plan=plan,scope="feasible_cost",source=fingerprint(raw))
    try:
        task = search.regroup(miplib.parse(raw),plan["cap"])
        src = search.program(plan)
        engine = native.Native(src)
        (out/"algorithm.orp").write_text(src,encoding="utf8")
        (out/"program.c").write_text(engine.source,encoding="utf8")
        save(out/"grouped.json",task)
        run = native.execute(task,engine)
        save(out/"native.json",run)
        calls = native.reference(engine,run)
        save(out/"replay.json",calls)
        sizes = {s["name"]:len(s["rows"]) for s in task["scenarios"]}
        row.update(program=engine.policy[0].id,native_source=engine.digest,
                   grouped=identity(SCHEMA,task),native=identity(SCHEMA,run),
                   replay=identity(SCHEMA,calls),calls=len(run["history"])-1,
                   rows=sum(sizes[n] for h in run["history"] for n in h["active"]),
                   steps=run["steps"],cost=run["history"][-1]["cost"])
        code,names = certificate(raw,task,plan,run,calls)
        (out/"certificate.lean").write_text(code,encoding="utf8")
        row.update(proof=kernel.digest(code),names=names)
        status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
        (out/"audit.log").write_text(log,encoding="utf8")
        row.update(status=status,axioms=axioms)
    except (ValueError,TimeoutExpired) as error:
        row.update(status="timeout" if isinstance(error,TimeoutExpired) else "open",reason=str(error))
    save(out/"report.json",row)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("design","pilot","output"):
        parser.add_argument("--"+k,type=Path,required=True)
    parser.add_argument("--digest",required=True)
    args = parser.parse_args()
    design = load(args.design)
    check(identity(SCHEMA,design)==args.digest,"design digest mismatch")
    raw,_ = miplib.registered(miplib.read_file(args.pilot))
    args.output.mkdir(parents=True)
    report = dict(schema="orproof.fold.transfer.v1",inventory=inventory(),design=args.digest,
                  source=fingerprint(raw),classification="development",lean=prior.m4_challenge.build(),
                  arms={},acceptance="open")
    kernel.lake(kernel.ROOT,"build","ORProof.Mps").check_returncode()
    for arm in ("base","joint"):
        plan = design["arms"][arm]["plan"]
        row = trial(raw,plan,args.output/arm)
        report["arms"][arm] = dict(status=row["status"],receipt=identity(SCHEMA,row))
        print(arm,row["status"],row.get("calls"),row.get("rows"),row.get("cost"),flush=True)
    check(report["inventory"]==inventory(),"inventory drift")
    save(args.output/"report.json",report)
    print(identity(report["schema"],report))
    return 0 if all(r["status"]=="accepted" for r in report["arms"].values()) else 2


if __name__ == "__main__":
    raise SystemExit(main())
