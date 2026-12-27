"""Joint proof for two typed runs on identical MPS bytes.

The earlier request is pinned separately. Neither point, price, nor exchange
metadata is accepted as an argument. The proposed edit must be checked by Lean.
"""
import argparse
import json
import re
from pathlib import Path
from time import perf_counter

from formal import kernel, stack_machine
from tests.p7 import machine_trial as trial


def earlier(run,already):
    data,_,program,instance,record = run
    enc = stack_machine.Encode.from_program(program,instance)
    xs = record["output"]["point"]["x"]
    stack,names = stack_machine.generate(enc.model(),enc.keys(),json.dumps(data),enc.report(record),[xs])
    _,sep,body = stack.partition("open ORProof.StackMachine")
    if not sep:
        raise ValueError("unknown stack module")
    controls = trial.trace_goals.declarations(trial.trace_goals.outline(program,record))
    names += ["ORProof.SparseControl.bind","controlCatalog","checkedVisits","controlCovered"]
    lines = ["namespace Earlier",sep]
    # The audit/host commands use quoted absolute names. Qualify the
    # previous program's own declarations, keeping one audit per shared lemma.
    for line in (body+controls).splitlines():
        if line.startswith("run_cmd "):
            if line.startswith("run_cmd ORProof.audit `ORProof."):
                if line.split("`")[-1] not in already:
                    raise ValueError("missing shared lemma audit")
                continue
            line = line.replace(" `"," `Earlier.")
        lines.append(line)
    lines.extend(["end Earlier",""])
    return "\n".join(lines),["Earlier."+n for n in names if not n.startswith("ORProof.")]


def compose(raw,old,proposal):
    trial.po.fields(proposal,["source","parts","witnesses"])
    if type(proposal["source"]) is not str or len(proposal["source"].encode())>65536:
        raise ValueError("expected one program")
    prior = trial.execute(raw,old["source"])
    current = trial.execute(raw,proposal["source"])
    if any(run[-1]["status"]!="execution_checked" for run in (prior,current)):
        raise ValueError("a transition needs two feasible runs")
    before,after = [trial.po.number(run[-1]["exit"]["objective"]) for run in (prior,current)]
    x,y = [run[-1]["output"]["point"]["x"] for run in (prior,current)]
    free = [i for i,(a,b) in enumerate(zip(x,y,strict=True)) if a!=b]
    edit = dict(old=x,free=free,local=[y[i] for i in free],before=before)
    target = dict(kind="optimal",model=trial.packing.digest(raw),value=after)
    goals,missing,code,names,lines = trial.linked_module(raw,target,dict(proposal,exchange=edit),current)
    info = dict(goal=target,exchange=edit,obligations=goals,missing=missing,
                prior_trace=trial.digest(prior[-1]),current_trace=trial.digest(current[-1]))
    if missing:
        return info,None,[],{}
    appended,declarations = earlier(prior,names)
    names += declarations+["priorInput","certifiedTransition"]
    claim = goals[-1]["claim"].removeprefix("∃ original, ")
    start = code.count("\n")+1
    code += "\n"+appended+f"""
theorem priorInput : Earlier.sourceMachine.inputs = ORProof.SparseMachine.inputs inputModel := by
  rw [Earlier.translation]
  decide +kernel
theorem certifiedTransition : ∃ original,
    ORProof.SparseMachine.Linked original Earlier.sourceMachine Earlier.observed {x} ∧
    ORProof.SparseControl.Covered Earlier.sourceMachine Earlier.controlSites Earlier.controlVisits ∧
    ORProof.SparseMachine.Linked original sourceMachine observed {y} ∧
    ORProof.SparseControl.Covered sourceMachine controlSites controlVisits ∧
    ({claim}) := by
  obtain ⟨original,linked,covered,h⟩ := certifiedResult
  have eq : original = inputModel := by
    have d := h.1
    rw [mapping] at d
    exact (Except.ok.inj d).symm
  subst original
  exact ⟨inputModel, ORProof.SparseMachine.connect priorInput Earlier.completeRun Earlier.answerBound,
    Earlier.controlCovered,linked,covered,h⟩
run_cmd ORProof.audit `priorInput
run_cmd ORProof.audit `certifiedTransition
"""
    lines.update({i:"prior_execution" for i in range(start,code.count("\n")+1)})
    return info,code,names,lines


def read(path,pin):
    payload = path.read_bytes()
    if trial.packing.digest(payload)!=pin:
        raise ValueError("different revision")
    return json.loads(payload,object_pairs_hook=trial.packing.unique)


def protocol():
    return dict(machine=trial.protocol(),transition=trial.packing.digest(
        Path(__file__).read_bytes().replace(b"\r\n",b"\n")))


def audit(previous,pin,proposal,out):
    """Rebuild from the pinned request. Never borrow claims from an older report."""
    start = perf_counter()
    prior = read(previous/"request.json",pin)
    trial.po.fields(prior,["protocol","submission","contract","model","parent"])
    raw = (previous/"input.mps").read_bytes()
    if (prior["model"]!=trial.packing.digest(raw) or prior["contract"]!="optimal"
            or prior["protocol"]!=trial.protocol() or trial.digest(prior)!=pin):
        raise ValueError("different parent model, encoding or protocol")
    req = dict(model=prior["model"],contract="strict_improvement_and_optimality",
               parent=pin,submission=proposal,protocol=protocol())
    out.mkdir(parents=True,exist_ok=False)
    (out/"prior").mkdir()
    trial.write(out/"prior"/"input.mps",raw)
    trial.write(out/"prior"/"request.json",trial.encoded(prior))
    trial.write(out/"request.json",trial.encoded(req))
    result = dict(request=trial.digest(req),parent=pin,status="open",lower=None,upper=None,
                  scope="two_typed_runs_one_model",family="open",frontend_correspondence="open")
    try:
        info,code,names,lines = compose(raw,prior["submission"],proposal)
        result.update(info)
        for label,submission in (("prior",prior["submission"]),("current",proposal)):
            run = trial.execute(raw,submission["source"])
            if trial.digest(run[-1])!=info[label+"_trace"]:
                raise ValueError("changed execution")
            trial.write(out/(label+".orp"),submission["source"].encode())
            trial.write(out/(label+".json"),trial.encoded(run[-1]))
        if code is None:
            result["first_failure"] = info["missing"][0]
        else:
            result["toolchain"] = trial.build()
            trial.write(out/"Generated.lean",code.encode())
            status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
            trial.write(out/"audit.log",log.encode())
            result.update(status=status,source=kernel.digest(code))
            if status=="accepted":
                value = info["goal"]["value"]
                result.update(lower=value,upper=value,axioms=axioms)
            else:
                match = re.search(r"Replay\.lean:(\d+):\d+: error:",log)
                result["first_failure"] = lines.get(int(match[1]),"translation") if match else "kernel"
    except (ValueError,trial.Diagnostic) as exc:
        result.update(status="open",first_failure="proposal",reason=str(exc)[:500])
    result["artifacts"] = trial.artifacts(out)
    result["seconds"] = perf_counter()-start
    trial.write(out/"report.json",trial.encoded(result))
    return result


def cold(path,pin,out):
    request = read(path/"request.json",pin)
    trial.po.fields(request,["model","contract","parent","submission","protocol"])
    if request["protocol"]!=protocol() or request["contract"]!="strict_improvement_and_optimality":
        raise ValueError("different transition protocol or contract")
    r = audit(path/"prior",request["parent"],request["submission"],out)
    old = json.loads((path/"report.json").read_bytes(),object_pairs_hook=trial.packing.unique)
    if (r["request"]!=pin or trial.artifacts(path)!=r["artifacts"]
            or {k:v for k,v in old.items() if k!="seconds"}!={k:v for k,v in r.items() if k!="seconds"}):
        raise ValueError("different transition evidence")
    return r


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("out",type=Path)
    cli.add_argument("--expect",required=True)
    args = cli.add_mutually_exclusive_group(required=True)
    args.add_argument("--submission",type=Path)
    args.add_argument("--replay",action="store_true")
    opts = cli.parse_args()
    if opts.replay:
        result = cold(opts.previous,opts.expect,opts.out)
    else:
        candidate = json.loads(opts.submission.read_bytes(),object_pairs_hook=trial.packing.unique)
        result = audit(opts.previous,opts.expect,candidate,opts.out)
    print(json.dumps(result,indent=2))
