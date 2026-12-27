"""Run a deterministic ORProof program on a small integer MPS.

The Python conversion proposes the machine input. Lean reconstructs the
table independently from decoded bytes before accepting an execution.
"""
import argparse
import json
from pathlib import Path
import re
from time import perf_counter

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.program import lower, replay, run
from formal import kernel, stack_machine
from orproof import packing, packing_proposal
from orproof.language import Profile
from orproof.packing_search import encoded, write
from tests.p7 import price_obligations as po
from tests.p7 import trace_goals, machine_violation

ROOT = Path(__file__).resolve().parents[2]
FUEL = 20000


def table(raw):
    kinds,terms,rhs,bounds = packing_proposal.parse(raw)
    obj, = [r for r,k in kinds.items() if k=="N"]
    n = len(bounds)
    if not 0<n<=64 or len(kinds)>65 or any(lo<0 or hi>1 for lo,hi in bounds):
        raise ValueError("expected a small binary MPS")
    a,b = [],[]
    for r,k in kinds.items():
        if k=="N":
            continue
        for sign in {"E":[1,-1],"L":[1],"G":[-1]}[k]:
            a.extend(sign*terms[r].get(j,0) for j in range(n))
            b.append(sign*rhs.get(r,0))
    for j,(lo,hi) in enumerate(bounds):
        for sign,v in [(-1,-lo),(1,hi)]:
            a.extend(sign if j==i else 0 for i in range(n))
            b.append(v)
    return dict(a=a,b=b,bias=-rhs.get(obj,0),cost=[terms[obj].get(j,0) for j in range(n)],
                m=len(b),n=n,size=len(a))


def task_for(data):
    params = dict(n="Nat",m="Nat",size="Nat",bias="Int",cost=["Vec","n","Int"],
                  a=["Vec","size","Int"],b=["Vec","m","Int"])
    dot = ["sum","j","n",["*",["at","a",["+",["*","i","n"],"j"]],["at","x","j"]]]
    problem = declare(dict(schema="orproof.problem.v1",params=params,
        decisions=dict(x=dict(type=["Vec","n","Nat"],domain=[0,1])),
        assumptions=[["==","size",["*","m","n"]]],
        constraints=[["<=",["maximum","i","m",["-",dot,["at","b","i"]],0],0]],
        direction="minimize",objective=["+","bias",["sum","j","n",
            ["*",["at","cost","j"],["at","x","j"]]]]))
    instance = problem.bind(data)
    # Do not give participants an exhaustive optimality oracle. The independent
    # sparse proof below always requires the original global lower bound.
    contract = declare_contract(problem,load(ROOT/"examples/contracts/family_feasible.json"))
    spec = load(ROOT/"examples/analysis/offline.json")
    spec["computation"]["observations"] = {k:dict(when="start",granularity="whole",provenance="input")
                                           for k in params}
    return declare_analysis(contract,spec),instance


def execute(raw,source):
    data = table(raw)
    task,instance = task_for(data)
    syntax,_ = Profile(source).compile()
    program = lower(task.contract.problem,syntax)
    record = run(program,task,instance,fuel=FUEL)
    replay(program,task,instance,record,fuel=FUEL)
    return data,syntax,program,instance,record


def linked_module(raw,goal,proposal,execution):
    """Translate a complete request. No Lean statements come from the submission."""
    xs = execution[-1]["output"]["point"]["x"]
    spec = dict(point=xs,parts=proposal["parts"])
    if "exchange" in proposal:
        spec["exchange"] = proposal["exchange"]
    goals,missing,proof,lines = po.generate(raw,goal,spec,proposal["witnesses"])
    if missing:
        return goals,missing,None,[],{}
    return link(execution,goals,proof,lines)


def violation_module(raw,execution):
    record = execution[-1]
    if record["status"]!="counterexample" or record["exit"].get("reason")!="infeasible_point":
        raise ValueError("expected a failed point")
    goals,proof = machine_violation.module(raw,record["output"]["point"]["x"])
    return link(execution,goals,proof,{},["ORProof.SparseViolation.refute"])


def link(execution,goals,proof,lines,extra=()):
    data,_,program,instance,record = execution
    xs = record["output"]["point"]["x"]
    enc = stack_machine.Encode.from_program(program,instance)
    if list(enc.params)!=["bias","m","n","size","a","b","cost"]:
        raise ValueError("unknown machine input order")
    stack,names = stack_machine.generate(enc.model(),enc.keys(),json.dumps(data),
                                       enc.report(record),[xs])
    # Keep the stack host expectations in their original lexical scope.
    header,marker,body = stack.partition("open ORProof.StackMachine")
    if not marker or not proof.startswith("import ORProof.Mps\n"):
        raise ValueError("unexpected module header")
    pre = header+"import ORProof.Mps\nsection\n"+marker+body+"\nend\n"
    delta = pre.count("\n")-1
    code = pre+proof.split("\n",1)[1]
    code += (ROOT/"library/p7/SparseMachine.lean").read_text(encoding="utf8")
    code += trace_goals.LIB.read_text(encoding="utf8")
    controls = trace_goals.declarations(trace_goals.outline(program,record))
    control_start = code.count("\n")+1
    code += controls
    names += ["ORProof.SparseControl.bind","controlCatalog","checkedVisits","controlCovered"]
    names.extend(extra)
    claim = goals[-1]["claim"].removeprefix("∃ original, ")
    position = code.count("\n")+1
    code += f"""theorem inputLink : sourceMachine.inputs = ORProof.SparseMachine.inputs inputModel := by
  rw [translation]
  decide +kernel
theorem certifiedResult : ∃ original,
    ORProof.SparseMachine.Linked original sourceMachine observed {xs} ∧
    ORProof.SparseControl.Covered sourceMachine controlSites controlVisits ∧
    ({claim}) := by
  obtain ⟨original,h⟩ := resultFromBytes
  have eq : original = inputModel := by
    have d := h.1
    rw [mapping] at d
    exact (Except.ok.inj d).symm
  subst original
  exact ⟨inputModel, ORProof.SparseMachine.connect inputLink completeRun answerBound,controlCovered,h⟩
run_cmd ORProof.audit `ORProof.SparseMachine.connect
run_cmd ORProof.audit `inputLink
run_cmd ORProof.audit `certifiedResult
"""
    mapping = {i+delta:name for i,name in lines.items()}
    mapping.update({i:"controlCovered" for i in range(control_start,position)})
    mapping.update({i:"inputLink" for i in range(position,position+3)})
    names += [g["name"] for g in goals]+["ORProof.SparseMachine.connect","inputLink","certifiedResult"]
    return goals,[],code,names,mapping


def protocol():
    sources = [Path(__file__), ROOT/"formal/ORProof/StackMachine.lean",
               ROOT/"formal/ORProof/StackDecode.lean", ROOT/"library/p7/SparseMachine.lean",Path(stack_machine.__file__),
               Path(trace_goals.__file__),trace_goals.LIB,
               Path(machine_violation.__file__),machine_violation.LIB,
               ROOT/"examples/contracts/family_feasible.json", ROOT/"examples/analysis/offline.json"]
    return dict(sparse=po.protocol(),files={f.name:packing.digest(f.read_bytes().replace(b"\r\n",b"\n"))
                                           for f in sources},fuel=FUEL)


def build():
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT,"build","ORProof.Expected","ORProof.Mps","ORProof.StackDecode").check_returncode()
    return version


def check(raw,goal,proposal,execution,out):
    out.mkdir()
    goals,missing,code,names,lines = linked_module(raw,goal,proposal,execution)
    report = dict(status="open",goal=goal,missing=missing,obligations=goals)
    if code is None:
        return report
    write(out/"Generated.lean",code.encode())
    status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
    write(out/"audit.log",log.encode())
    report.update(source=kernel.digest(code),status=status)
    if status=="accepted":
        report["axioms"] = axioms
    else:
        error = re.search(r"Replay\.lean:(\d+):\d+: error: ([^\n]*)",log)
        if error:
            report.update(first_failure=lines.get(int(error[1]),"execution_or_translation"),
                          diagnostic=error[2])
            if (error[2]=="tactic 'decide' proved that the proposition" and
                    re.match(r"\n(?:  [^\n]*\n)+is false\r?\n",log[error.end():])):
                report.update(status="invalid_witness",kernel_status=status)
    return report


def digest(obj):
    return packing.digest(encoded(obj))


def artifacts(path):
    result = {}
    for f in path.rglob("*"):
        if f.is_symlink():
            raise ValueError("linked evidence")
        if f.is_file() and f!=path/"report.json" and f.name!="audit.log":
            result[f.relative_to(path).as_posix()] = packing.digest(f.read_bytes())
    return result


def source_issue(source,issue):
    """Map the offending IR node back to its submitted statement, without guessing a fix."""
    from orproof.driver import issue_location
    result = issue.record()
    try:
        _,spans = Profile(source).compile()
    except Diagnostic:
        spans = {}
    location = issue_location(issue.path,spans)
    lines = source.splitlines()
    if location and 1<=location["line"]<=len(lines):
        line = lines[location["line"]-1]
        result.update(source=location,statement=line.strip()[:500])
        if (issue.code=="E_TYPE" and issue.expected=="Nat" and issue.actual=="Int"
                and line.lstrip().startswith("update ")):
            result["rule"] = ("State types follow their initializers. Nonnegative integer literals "
                              "infer Nat. Subtraction returns Int. Updates must preserve the target type.")
    return result


def audit(raw,submission,out,*,parent=None):
    """The objective is always exact minimization, never selected by the submitter."""
    start = perf_counter()
    out.mkdir(parents=True,exist_ok=False)
    request = dict(model=packing.digest(raw),contract="optimal",protocol=protocol(),
                   submission=submission,parent=parent)
    write(out/"input.mps",raw)
    write(out/"request.json",encoded(request))
    report = dict(request=digest(request),model=request["model"],parent=parent,
                  status="open",lower=None,upper=None,scope="typed_machine_instance",
                  frontend_correspondence="open",family="open")
    step = "submission"
    try:
        po.fields(submission,["source","parts","witnesses"]+
                  (["exchange"] if isinstance(submission,dict) and "exchange" in submission else []))
        source = submission["source"]
        if type(source) is not str or len(source.encode())>65536:
            raise ValueError("single ORProof program required")
        write(out/"program.orp",source.encode())
        step = "execution"
        execution = execute(raw,source)
        data,syntax,program,instance,record = execution
        write(out/"execution.json",encoded(record))
        write(out/"syntax.json",encoded(syntax))
        write(out/"data.json",encoded(data))
        enc = stack_machine.Encode.from_program(program,instance)
        report.update(program=program.id,trace=digest(record),runtime=record["status"])
        index = trace_goals.outline(program,record)
        write(out/"controls.json",encoded(dict(index,model=request["model"],revision=report["request"],
                                               program=program.id,trace=report["trace"])))
        if record["status"]!="execution_checked":
            report.update(status="execution_open",first_failure=step)
            failed = trace_goals.failed(record)
            if failed:
                report.update(first_failure=failed["path"],control_failure=failed)
            elif record["status"]=="counterexample" and record["exit"].get("reason")=="infeasible_point":
                step = "violation"
                report["toolchain"] = build()
                goals,_,code,names,_ = violation_module(raw,execution)
                folder = out/"violation"
                folder.mkdir()
                write(folder/"Generated.lean",code.encode())
                status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
                write(folder/"audit.log",log.encode())
                item = dict(status=status,source=kernel.digest(code),obligations=goals)
                report["violation"] = item
                if status=="accepted":
                    witness = machine_violation.witness(log)
                    item.update(witness=witness,axioms=axioms)
                    write(folder/"witness.json",encoded(witness))
        else:
            # Screening only. This does not classify algorithm originality.
            structure = [re.sub(r"\.num \(-?\d+\)",".num _",enc.proc(p)) for p in program.procedures]
            report["shape"] = digest(structure)
            write(out/"structure.json",encoded(structure))
            write(out/"machine.json",encoded(enc.keys()))
            step = "proof"
            value = po.number(record["exit"]["objective"])
            target = dict(model=request["model"],kind="optimal",value=value)
            report["toolchain"] = build()
            result = check(raw,target,submission,execution,out/"optimal")
            report["optimal"] = result
            if result["status"]=="accepted":
                report.update(status="accepted",lower=value,upper=value)
            else:
                where = result.get("first_failure") or next(iter(result["missing"]),step)
                report.update(first_failure=where,status=result["status"])
                # A failed or absent lower bound grants no mathematical claim.
                # A separately checked execution can still establish an upper bound.
                upper = check(raw,dict(target,kind="upper"),dict(parts=[],witnesses={}),execution,out/"upper")
                report["feasibility"] = upper
                if upper["status"]=="accepted":
                    report["upper"] = value
    except (Diagnostic,ValueError) as e:
        report.update(status="open",first_failure=step,reason=str(e)[:500])
        if step=="execution" and isinstance(e,Diagnostic):
            report["diagnostic"] = source_issue(source,e)
    report["artifacts"] = artifacts(out)
    report["seconds"] = perf_counter()-start
    write(out/"report.json",encoded(report))
    return report


def cold(prior,out,pin):
    """Re-execute only the data in a separately pinned request."""
    payload = (prior/"request.json").read_bytes()
    if packing.digest(payload)!=pin:
        raise ValueError("revision mismatch")
    request = json.loads(payload,object_pairs_hook=packing.unique)
    po.fields(request,["model","contract","protocol","submission","parent"])
    raw = (prior/"input.mps").read_bytes()
    if (request["protocol"]!=protocol() or request["model"]!=packing.digest(raw)
            or request["contract"]!="optimal"):
        raise ValueError("task or implementation changed")
    current = audit(raw,request["submission"],out,parent=request["parent"])
    old = json.loads((prior/"report.json").read_bytes(),object_pairs_hook=packing.unique)
    if (current["request"]!=pin or artifacts(prior)!=current["artifacts"] or
            {k:v for k,v in old.items() if k!="seconds"} !=
            {k:v for k,v in current.items() if k!="seconds"}):
        raise ValueError("different replay evidence")
    return current


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input",type=Path)
    cli.add_argument("out",type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--submission",type=Path)
    mode.add_argument("--replay",metavar="PIN")
    args = cli.parse_args()
    result = (cold(args.input,args.out,args.replay) if args.replay is not None else
              audit(packing.read(args.input),json.loads(args.submission.read_bytes(),object_pairs_hook=packing.unique),
                    args.out))
    print(json.dumps({k:result[k] for k in ("status","request","lower","upper","seconds")}))
    raise SystemExit(0 if result["status"]=="accepted" else 2)
