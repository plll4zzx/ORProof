"""Joint proof of an infeasible-to-feasible repair on one byte-identical MPS.

The parent is a pinned machine_trial request. Neither point, objective value
nor failed row is trusted. The guarantee is selected outside the proposal.
"""
import argparse
import json
from pathlib import Path
from time import perf_counter

from formal import kernel
from tests.p7 import machine_transition as transition, machine_trial as trial

LIB = trial.ROOT/"library/p7/SparseRepair.lean"
LEMMAS = ["ORProof.SparseRepair."+k for k in ("inspections","decrease","repair")]


def protocol():
    return dict(transition=transition.protocol(),repair={
        path.name:trial.packing.digest(path.read_bytes().replace(b"\r\n",b"\n"))
        for path in (LIB,Path(__file__))})


def compose(raw,old,proposal,kind):
    if kind not in ("upper","optimal"):
        raise ValueError("expected a primal guarantee")
    for submission in (old,proposal):
        trial.po.fields(submission,["source","parts","witnesses"])
        src = submission["source"]
        if type(src) is not str or len(src.encode())>65536:
            raise ValueError("expected one program")
    if kind=="upper" and (proposal["parts"]!=[] or proposal["witnesses"]!={}):
        raise ValueError("unexpected certificate for feasibility")
    prior = trial.execute(raw,old["source"])
    current = trial.execute(raw,proposal["source"])
    a,b = prior[-1],current[-1]
    if a["status"]!="counterexample" or a["exit"].get("reason")!="infeasible_point":
        raise ValueError("prior run needs a returned infeasible point")
    if b["status"]!="execution_checked":
        raise ValueError("revised point must be feasible")
    x,y = a["output"]["point"]["x"],b["output"]["point"]["x"]
    goal = dict(kind=kind,model=trial.packing.digest(raw),value=trial.po.number(b["exit"]["objective"]))
    goals,missing,code,names,_ = trial.linked_module(raw,goal,proposal,current)
    claim = goals[-1]["claim"].removeprefix("∃ original, ")
    final = f"""∃ original,
    ORProof.SparseMachine.Linked original Earlier.sourceMachine Earlier.observed {x} ∧
    ORProof.SparseControl.Covered Earlier.sourceMachine Earlier.controlSites Earlier.controlVisits ∧
    ORProof.SparseMachine.Linked original sourceMachine observed {y} ∧
    ORProof.SparseControl.Covered sourceMachine controlSites controlVisits ∧
    Violated bytesIn original {x} offending ∧
    FixedRow original offending (point {x}) (point {y}) ∧
    ({claim})"""
    goals.extend([
        dict(name="priorInput",depends=["mapping","Earlier.translation"],
             claim="Earlier.sourceMachine.inputs = ORProof.SparseMachine.inputs inputModel"),
        dict(name="priorFailure",depends=["mapping"],claim=f"Violated bytesIn inputModel {x} offending"),
        dict(name="certifiedRepair",depends=["priorInput","priorFailure","Earlier.completeRun",
             "Earlier.answerBound","Earlier.controlCovered","certifiedResult","fixedRow"],claim=final)])
    info = dict(goal=goal,obligations=goals,missing=missing,prior_trace=trial.digest(a),current_trace=trial.digest(b))
    if missing:
        return info,None,[],a,b
    appended,other = transition.earlier(prior,names)
    code += "\n"+appended+trial.machine_violation.LIB.read_text(encoding="utf8")+"\n"+LIB.read_text(encoding="utf8")
    code += """
open ORProof.SparseViolation ORProof.SparseRepair
def FixedRow (m : Model) (w : Witness) (x y : Point) : Prop :=
  ∃ r, m.rows[w.index]? = some r ∧ Progress x y r ∧ (locate x y r).1 ≤ r.length

theorem fixedRow {bs : List Nat} {m : Model} {w : Witness} {xs : List Int} {y : Point}
    (bad : Violated bs m xs w) (ok : Feasible m y) : FixedRow m w (point xs) y := by
  obtain ⟨r,atRow,eq,pos⟩ := bad.2.2.1
  have unit : point xs 0 = y 0 := ok.1.symm
  exact ⟨r,atRow,repair unit (eq.symm ▸ pos) (ok.2 r (List.mem_of_getElem? atRow))⟩
"""
    code += f"""
def offending : Witness := readViolation {json.dumps(raw.decode("ascii"))} {json.dumps(json.dumps(x))}
theorem priorInput : {goals[-3]["claim"]} := by
  rw [Earlier.translation]
  decide +kernel
theorem priorFailure : {goals[-2]["claim"]} :=
  ORProof.SparseViolation.refute (by decide +kernel)
theorem certifiedRepair : {final} := by
  obtain ⟨original,linked,covered,h⟩ := certifiedResult
  have same : original = inputModel := by
    have d := h.1
    rw [mapping] at d
    exact (Except.ok.inj d).symm
  subst original
  exact ⟨inputModel,ORProof.SparseMachine.connect priorInput Earlier.completeRun Earlier.answerBound,
         Earlier.controlCovered,linked,covered,priorFailure,fixedRow priorFailure h.2.1,h⟩
#eval IO.println ("{trial.machine_violation.MARK}" ++ (Lean.toJson offending).compress)
"""
    extra = LEMMAS+["ORProof.SparseViolation.refute","fixedRow","priorInput","priorFailure","certifiedRepair"]
    code += "".join("run_cmd ORProof.audit `"+name+"\n" for name in extra)
    return info,code,names+other+extra,a,b


def audit(previous,pin,proposal,kind,out):
    start = perf_counter()
    prior = transition.read(previous/"request.json",pin)
    trial.po.fields(prior,["protocol","submission","contract","model","parent"])
    raw = (previous/"input.mps").read_bytes()
    if (trial.packing.digest(raw)!=prior["model"] or prior["protocol"]!=trial.protocol()
            or prior["contract"]!="optimal" or trial.digest(prior)!=pin):
        raise ValueError("different parent model or protocol")
    request = dict(model=prior["model"],parent=pin,contract="repair",guarantee=kind,
                   submission=proposal,protocol=protocol())
    out.mkdir(parents=True,exist_ok=False)
    (out/"prior").mkdir()
    trial.write(out/"prior"/"input.mps",raw)
    trial.write(out/"prior"/"request.json",trial.encoded(prior))
    trial.write(out/"request.json",trial.encoded(request))
    result = dict(request=trial.digest(request),parent=pin,status="open",lower=None,upper=None,
                  scope="two_typed_runs_one_model",family="open",frontend_correspondence="open")
    try:
        info,code,names,prior_run,current = compose(raw,prior["submission"],proposal,kind)
        result.update(info)
        for label,record in (("prior",prior_run),("current",current)):
            trial.write(out/(label+".json"),trial.encoded(record))
        if code is None:
            result["first_failure"] = info["missing"][0]
        else:
            result["toolchain"] = trial.build()
            trial.write(out/"Generated.lean",code.encode())
            status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
            trial.write(out/"audit.log",log.encode())
            result.update(status=status,source=kernel.digest(code))
            if status=="accepted":
                bad = trial.machine_violation.witness(log)
                value = info["goal"]["value"]
                result.update(violation=bad,upper=value,lower=value if kind=="optimal" else None,axioms=axioms)
            else:
                result["first_failure"] = "kernel"
    except (ValueError,trial.Diagnostic) as exc:
        result.update(status="open",first_failure="proposal",reason=str(exc)[:500])
    result["artifacts"] = trial.artifacts(out)
    result["seconds"] = perf_counter()-start
    trial.write(out/"report.json",trial.encoded(result))
    return result


def cold(path,pin,out):
    req = transition.read(path/"request.json",pin)
    trial.po.fields(req,["model","contract","guarantee","parent","submission","protocol"])
    if req["protocol"]!=protocol() or req["contract"]!="repair":
        raise ValueError("different repair contract or version")
    r = audit(path/"prior",req["parent"],req["submission"],req["guarantee"],out)
    old = json.loads((path/"report.json").read_bytes(),object_pairs_hook=trial.packing.unique)
    if (r["request"]!=pin or trial.artifacts(path)!=r["artifacts"] or
            {k:v for k,v in old.items() if k!="seconds"}!={k:v for k,v in r.items() if k!="seconds"}):
        raise ValueError("different repair evidence")
    return r


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("out",type=Path)
    cli.add_argument("--expect",required=True)
    cli.add_argument("--submission",type=Path)
    cli.add_argument("--guarantee",choices=("upper","optimal"))
    cli.add_argument("--replay",action="store_true")
    args = cli.parse_args()
    if args.replay and not (args.submission or args.guarantee):
        result = cold(args.previous,args.expect,args.out)
    elif not args.replay and args.submission and args.guarantee:
        proposal = json.loads(args.submission.read_bytes(),object_pairs_hook=trial.packing.unique)
        result = audit(args.previous,args.expect,proposal,args.guarantee,args.out)
    else:
        cli.error("supply --replay or both --submission and --guarantee")
    print(json.dumps(result,indent=2))
