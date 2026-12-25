"""Generate instance obligations, with independent decoding and replay by the frozen Lean stack."""
import json
import os
import re
import subprocess
from dataclasses import replace
from hashlib import sha256
from pathlib import Path

from core import semantics
from core.analysis import declare_analysis
from core.math import Diagnostic, identity, load
from core.program import lower, replay, run
from core.wire import REPORT, MODULE
from . import construction, objects
from formal import expected, kernel, stack_machine
from frontends.program import _location
from .inline import Unsupported, flatten
from .integer import Profile, specialize
from .cost import measured, observe, compilation
from . import transfer, family, feedback, modules, diagnosis, math_modules, cut_modules, revisions
from checks import freeze
from frontends.analysis import inputs
from frontends.program import inspect

ROOT = kernel.ROOT.parent
SCHEMA = "orproof.session.v1"


def check(ok,message):
    if not ok:
        raise ValueError(message)


def save(path,data):
    with path.open("x",encoding="utf8") as f:
        json.dump(data,f,sort_keys=True,ensure_ascii=False,separators=(",",":"))
        f.write("\n")


def inventory():
    result = freeze.verify(expect=os.environ.get('ORPROOF_BASELINE'))
    check(result["status"]=="unchanged","protected source drift")
    return result["current"]


def literal(data):
    return expected.literal(REPORT.encode(data,"/stack").decode())


def obligations(profile, raw, ir, versions, goals=None, partition=None):
    bridge = (ROOT/"library/p7/ExecutionBridge.lean").read_text(encoding="utf8")
    lines = [bridge,"open ORProof ORProof.Semantics ORProof.StackMachine",
             "set_option maxHeartbeats 20000000","set_option maxRecDepth 20000"]
    names = ["ORProof.ExecutionBridge.endpoint","ORProof.ExecutionBridge.compare"]
    host = expected.Expectations()
    host.require("ExecutionBridge","endpoint","compare")

    def data(name,kind,value):
        lines.append(f"def {name} : {kind} := {value}")
        host.data(name,kind,value)

    def theorem(name,statement,proof):
        lines.append(f"theorem {name} : {statement} := {proof}")
        if goals is not None and not name.startswith("lemma"):
            goals[name] = statement
        host.theorem(name,statement)
        names.append(name)

    if partition:
        partition.begin(lines,names)
    if ir is not None:
        data("target","Task","readTask "+expected.literal(raw.decode("ascii")))
    for i,d in enumerate(profile.declarations):
        args = " ".join(f"(x{j} : Int)" for j in range(len(d["params"])))
        if "generated" in d:
            item = d["generated"]
            if d["kind"]=="lemma":
                theorem(f"lemma{i}",item["statement"],item["proof"])
            else:
                if "updates" in item:
                    data(f"updates{i}",item["plan_type"],item["value"])
                data(f"term{i}",item["signature"],item.get("execute",item["value"]))
                lines[-1] = item.get("structure","")+lines[-1]
                if d.get("form")=="inductive":
                    theorem(f"foldEq{i}",*construction.fold_agreement(i,d))
                if "correspondence" in item:
                    theorem(f"stateEq{i}",item["correspondence"],"by intros; rfl")
                for j,goal in enumerate(item.get("updates",[])):
                    theorem(f"updateEq{i}_{j}",goal,"by intros; rfl")
        elif d["kind"]=="lemma":
            statement = ("∀ "+args+", " if args else "")+d["rhs"]
            proof = ["by"]
            if args:
                proof.append("  intro "+" ".join(f"x{j}" for j in range(len(d["params"]))))
            if d["binders"] and d["premise"]:
                proof.append("  intro premise")
            for j,b in enumerate(d["binders"]):
                if b["kind"]=="forall":
                    proof.append(f'  intro {b["var"]} h{j}')
                else:
                    proof.append(f'  let {b["var"]} : Int := {b["witness"]}')
                    proof.append(f'  refine ⟨{b["var"]}, by omega, ?_⟩')
            if d["use"]:
                use = d["use"]
                proof.append(f'  have prior := lemma{use["index"]} '+" ".join(use["arguments"]))
            proof.append("  first | assumption | omega")
            theorem(f"lemma{i}",statement,"\n".join(proof))
        else:
            kind = "Int" if d["kind"]=="define" else "Prop"
            signature = "Int → "*len(d["params"])+kind
            value = (f"fun {args} => " if args else "")+d["rhs"]
            data(f"term{i}",signature,value)
        if partition:
            partition.mark(d,lines,names,host)

    if ir is None:
        check(profile.declarations,"no mathematical declarations")
        if profile.hints:
            profile.math_source = ("\n".join(lines[4:])+"\n",names[2:],list(host.body),list(host.goals))
        lines.extend(f"run_cmd ORProof.audit `{n}" for n in names)
        return host.attach("\n".join(lines)+"\n",names)

    for tag,(program,record) in versions.items():
        enc = stack_machine.Encode.from_program(program,ir.instance)
        data(tag+"Source","Program",'readStackMachine '+literal(enc.keys())+' "{}"')
        data(tag+"IR","Program",enc.model())
        data(tag+"Log","Report","readStackReport "+literal(enc.report(record)))
        theorem(tag+"Translation",f"{tag}Source = {tag}IR","rfl")
        theorem(tag+"Run",f"Certified {tag}Source {tag}Log",f"""by
  rw [{tag}Translation]
  exact (StackMachine.exact _ _).mp (by first | decide +kernel | fail "invalid execution")""")

    if profile.solves:
        solver = len(versions["before"][0].procedures)-1
        theorem("children",f"ExecutionBridge.Solves beforeSource {solver} beforeLog",
                "ExecutionBridge.solves beforeRun (by decide +kernel)")
    point = versions["before"][1]["output"]["point"]
    answer = [point[key] for key in ir.order]
    names_in_order = [d.name for d in ir.instance.problem.decisions]
    cells = "["+",".join(f"[recovered.getD {ir.order.index(k)} 0]" for k in names_in_order)+"]"
    check(all(type(v) is int for v in answer),"integer answer required")
    data("recovered","Point",str(answer))
    if "after" in versions:
        theorem("correspondence",f"ExecutionBridge.Agree beforeSource afterSource {cells}",
                "ExecutionBridge.compare beforeRun afterRun (by decide +kernel) (by decide +kernel)")
    else:
        theorem("answer",f"∀ r, Certified beforeSource r → r.answer = {cells}",
                """by
  intro r h
  rw [StackMachine.unique h beforeRun]
  decide +kernel""")
    # Split list shape only. omega proves the universally quantified integer bound.
    split = []
    for j in range(len(answer)):
        split.extend(["  cases tail with", "  | nil => simp [target,inside] at h",f"  | cons x{j} tail =>"])
    cases = "\n".join("  "*(i//3)+line for i,line in enumerate(split))
    indent = "  "*len(answer)
    value = versions["before"][1]["exit"].get("objective")
    check(type(value) is int,"expected integer objective")
    direct = f"""by
  refine ⟨show valid target = true by decide +kernel, by decide +kernel, ?_, ?_⟩
  · change inside target.variables recovered ∧ safe target recovered = true
    simp [target, recovered, inside, safe, accepts, dot]
  intro tail h
  change inside target.variables tail ∧ safe target tail = true at h
  change better target (cost target recovered) (cost target tail) = true
{cases}
{indent}  cases tail with
{indent}  | cons _ _ => simp [target,inside] at h
{indent}  | nil =>
{indent}    simp [target, inside, safe, accepts, dot, cost, better, recovered] at h ⊢
{indent}    <;> omega"""
    if profile.blocks:
        transfer.bindings(profile,versions["before"][0],theorem)
    if profile.levels:
        child,args = transfer.obligations(profile,ir,semantics.read(raw),theorem,cases,indent)
        direct = f"""by
  refine ⟨show valid target = true by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [← recoveryPoint]
    exact recoveryDomain {args} child{child}.1
  intro tail h
  change better target (cost target recovered) (cost target tail) = true
  rw [← recoveryPoint, recoveryCost {args} child{child}.1]
  exact transferBound tail h"""
    theorem("original",f"Claim target recovered ({value} : Int)",direct)
    lines.extend(f"run_cmd ORProof.audit `{n}" for n in names)
    return host.attach("\n".join(lines)+"\n",names)


def audit_math(partition,report,code,names):
    if partition is None:
        return measured("proof",compilation,"math","cold",code,kernel.audited_module,kernel.ROOT,code,names)
    reuse = measured("proof",partition.audit,code,names,report["revision"])
    status,axioms,log = measured("cold_proof",compilation,"math","cold",code,kernel.audited_module,kernel.ROOT,code,names)
    cut_modules.crosscheck(reuse,status,axioms,code)
    report["math_work"] = dict(reuse["work"],cold_checked=reuse.get("cold_checked",False),
                               cold_bytes=len(code.encode()))
    return status,axioms,log


def evaluate(profile,code,names,out,report):
    """Reconstruct typed literals from the trace and prove every output equality."""
    observations = []
    commands = ""
    for i,d in enumerate(profile.declarations):
        if d.get("form") not in ("observe","emit","solveFold"):
            continue
        signature = d["generated"]["signature"]
        schema = objects.shape(profile.declarations,signature)
        observations.append((i,d["name"],signature,schema))
        rendered = objects.render(schema,f"term{i}")
        commands += f'#eval IO.println ("ORP{i}=" ++ {rendered})\n'
    execution = code+commands
    (out/"Execution.lean").write_text(execution,encoding="utf8")
    status,_,log = measured("execution",kernel.audited_module,kernel.ROOT,execution,names)
    (out/"evaluation.log").write_text(log,encoding="utf8")
    check(status=="accepted","Lean execution failed")
    output = {}
    host = expected.Expectations()
    claims = []
    for i,key,signature,schema in observations:
        values = re.findall(rf"^ORP{i}=([^\r\n]+)",log,re.M)
        check(len(values)==1,"missing or duplicated observation")
        path = "/output/"+key
        output[key] = MODULE.parse(MODULE.text(values[0].encode(),path),path)
        literal_value = objects.literal(schema,output[key],path)
        name = f"observed{i}"
        statement = f"term{i} = ({literal_value} : {signature})"
        claims.append(f"theorem {name} : {statement} := by rfl\nrun_cmd ORProof.audit `{name}\n")
        host.theorem(name,statement)
    module = code+"".join(claims+host.body)
    audited = [*names,*host.goals,*("host_"+n for n in host.goals)]
    (out/"Evaluation.lean").write_text(module,encoding="utf8")
    status,axioms,log = measured("proof",kernel.audited_module,kernel.ROOT,module,audited)
    (out/"evaluation-proof.log").write_text(log,encoding="utf8")
    check(status=="accepted","unproved execution output")
    report.update(output=output,status="executed",exit_status="execution_checked",
                  execution_module=kernel.digest(execution),evaluation_module=kernel.digest(module),evaluation_axioms=axioms)


def issue_location(path,spans):
    if path.startswith("/line/"):
        parts = path.split("/")
        return dict(line=int(parts[2]),column=int(parts[3]) if len(parts)>3 and parts[3].isdigit() else 1)
    return _location(path,spans)


def revision(spec,profile,spans,task,instance,program,source,model):
    """Canonical source binding, shared by inspection, execution and proof generation."""
    typed = None
    if program is not None:
        typed = dict(program=program.id,task=task.id,contract=task.contract.id,
                     problem=program.problem,subject=program.bind(task).id,
                     instance=instance.id if instance else None,
                     procedures=[p.key() for p in program.procedures],
                     index=inspect(program,task,spans))
    body = dict(schema="orproof.ir.v1",source=kernel.digest(source),model=model,
                syntax=spec,declarations=profile.declarations,solves=profile.solves,
                typed=typed,locations={k:list(v) for k,v in spans.items()})
    if profile.modules:
        entry = next(m for m in profile.modules.values() if "source" not in m)
        if profile.hints:
            entry["proofs"] = profile.hints
        entry["uses"] = {k:sorted(profile.uses[line]) for k,(line,_) in spans.items() if line in profile.uses}
        missing = set(profile.uses)-{line for line,_ in spans.values()}
        if missing:
            entry["uses"]["*"] = sorted(set.union(*(profile.uses[line] for line in missing)))
        body.update(modules=profile.modules)
    if profile.blocks:
        body.update(integer=profile.blocks,recovery=profile.mapping)
    return dict(body,id=identity("orproof.ir.v1",body))


def execute(version,task,instance,tag,options,out,report,profile,spans):
    record = run(version,task,instance,**options)
    replay(version,task,instance,record,**options)
    save(out/(tag+".json"),record)
    report["versions"][tag] = dict(program=version.id,steps=len(record["trace"]),
                                    record=identity(SCHEMA,record),exit=record.get("exit"),
                                    status=record["status"])
    if "diagnostic" in record:
        error = record["diagnostic"]
        path = error["path"]
        if record["trace"] and tag=="before":
            event = record["trace"][-1]
            proc = next(p for p in version.procedures if p.name==event["procedure"])
            site = proc.blocks[event["block"]].path
            if site in profile.solves:
                spans[path] = spans[site]
        if path.endswith("/limit"):
            raise Diagnostic("E_BUDGET",path,"more recursive frames",report["depth"])
        raise Diagnostic(error["code"],path,error["expected"],error["actual"])
    check("output" in record,"incomplete execution")
    return version,record


def compare_receipt(folder,out,report):
    """Compare independently rebuilt artifacts. Never run a module from the prior directory."""
    saved = load(folder/"report.json")
    check(identity(SCHEMA,saved)==identity(SCHEMA,report),"report mismatch")
    for name in report.get("fold_modules",{}):
        check((folder/name).read_bytes()==(out/name).read_bytes(),name+" mismatch")
    if report.get("children"):
        for i in range(len(report["children"])):
            name = f"Child{i}.lean"
            check((folder/name).read_bytes()==(out/name).read_bytes(),name+" mismatch")
    for name in ("Family.lean","Math.lean","requests.json","specialized.json","ir.json","program.json","before.json","after.json","Replay.lean","Execution.lean","Evaluation.lean","family.json"):
        path = out/name
        if path.exists():
            check((folder/name).read_bytes()==path.read_bytes(),name+" mismatch")


@observe
def study(raw,source,out,depth=None,*,action="prove",standard=None,fuel=100000,limit=1,data_path=None,
          previous=None,receipt=None,reviewed=(),structured=False,solver=None,timeout_ms=10000,request_limit=64,entry=None,shared_policy="isolate"):
    """Use one typed program. Bounded inlining is a separately requested experiment."""
    report = dict(inventory=inventory(),source=kernel.digest(source),
                  input=sha256(raw).hexdigest() if raw is not None else None,
                  schema=SCHEMA,agent="not_run",status="open",family="open",native_refinement="open",
                  depth=depth,versions={},action=action,fuel=fuel,limit=limit)
    spans,proof,old = {},{},None
    try:
        stage = "parse"
        check(data_path is None or action=="evaluate","external objects require evaluate")
        check(shared_policy in ("batch","cold","isolate"),"invalid shared policy")
        if previous:
            report["shared_policy"] = shared_policy
        if structured:
            from core.math import loads
            profile = Profile("")
            spec = loads(source)
        else:
            profile = Profile(source)
            if action=="evaluate":
                profile.external = {}
                if data_path is not None:
                    text = MODULE.read(data_path,"/data")
                    report["input"] = kernel.digest(text)
                    profile.external = MODULE.parse(text,"/data")
                    check(type(profile.external) is dict,"expected data object")
            standalone = measured("compile",modules.resolve,profile,entry,declarations_only=action in ("lemmas","evaluate"))
            if standalone:
                spec = dict(schema="orproof.math.v1")
            else:
                spec,spans = measured("compile",profile.compile)
        if action=="evaluate":
            check(not structured and standalone and raw is None and standard is None,
                  "evaluate requires a standalone math module")
            from core.math.data import fields
            keys = [d["name"] for d in profile.declarations if d.get("form")=="input"]
            fields(profile.external,"/data",keys)
            check(keys or data_path is None,"unexpected data file")
            check(any(d.get("form") in ("observe","emit","solveFold") for d in profile.declarations),"missing observation")
            if hasattr(profile,"fold"):
                check(type(fuel) is int and fuel>0,"invalid fold budget")
                check(type(timeout_ms) is int and 0<timeout_ms<=3600000,"invalid solver budget")
                check(type(request_limit) is int and request_limit>=0,"invalid request limit")
                spec["fold"] = profile.fold
                report.update(children=[],visits=[],timeout_ms=timeout_ms,request_limit=request_limit)
        if profile.hints:
            check(standard is not None and not reviewed,"proof annotations require scalar family input")
        if profile.blocks:
            check(raw is not None and depth is None,"integer blocks require direct fixed-task execution")
            check(type(timeout_ms) is int and 0<timeout_ms<=3600000,"invalid solver budget")
            check(type(request_limit) is int and request_limit>=0,"invalid request limit")
            report.update(children=profile.transcript,visits=profile.visits,timeout_ms=timeout_ms,request_limit=request_limit)
        save(out/"program.json",spec)
        report.update(declarations=profile.declarations,solves=profile.solves,lowered=identity(SCHEMA,spec))
        versions,ir,task,instance,program,model = {},None,None,None,None,None
        stage = "task"
        if raw is not None:
            ir = measured("compile",semantics.lower,raw)
            analysis = load(ROOT/"examples/analysis/offline.json")
            analysis["computation"]["observations"] = {}
            task = declare_analysis(ir.contract,analysis)
            instance,model = ir.instance,report["input"]
        elif standard is not None:
            problem,contract,analysis,data = standard
            task,cases = measured("compile",inputs,problem,contract,analysis,data)
            instance = cases[0] if cases else None
            model = [sha256(Path(f).read_bytes()).hexdigest() for f in (problem,contract,analysis,*data)]
        else:
            check(action in ("lemmas","evaluate"),"expected fixed task or problem, contract and analysis")
            if data_path is not None:
                model = dict(raw=report["input"],decoded=profile.external)
        if task is not None:
            report.update(task=task.id,instance=instance.id if instance else None)
            stage = "lower"
            clashes = profile.functions.intersection(p.name for p in task.contract.problem.params)
            if clashes:
                raise Diagnostic("E_NAME","/params","input distinct from indexed function",sorted(clashes))
            program = measured("compile",lower,task.contract.problem,spec)
        unit = measured("compile",revision,spec,profile,spans,task,instance,program,source,model)
        report["revision"] = unit["id"]
        save(out/"ir.json",unit)
        if previous:
            stage = "revision"
            old = measured("revision",load,previous/"ir.json")
            base = set(unit)-{"integer","recovery","modules"}
            check(type(old) is dict and set(old)-{"modules"} in (base,base|{"integer","recovery"})
                  and old.get("schema")==unit["schema"],
                  "expected previous ORProof IR")
            prior = old.pop("id")
            check(prior==identity("orproof.ir.v1",old),"invalid previous IR")
            report["parent"] = prior
            report["declaration_changes"] = measured("revision",feedback.declaration_changes,old["declarations"],profile.declarations)
            keys = set(unit)-{"id"}
            report["changed"] = sorted((keys ^ set(old)) | {
                k for k in keys & set(old) if identity(k,unit[k])!=identity(k,old[k])})
        revisions.bind(report,unit)
        partition = None
        if (old and shared_policy!="cold" and profile.modules and profile.declarations
                and not any(d.get("form") in ("machine","inductive") for d in profile.declarations)):
            partition = math_modules.Partition(report["declaration_changes"],shared_policy)
        if receipt:
            stage = "replay"
            saved = load(receipt/"report.json")
            check(type(saved) is dict and saved.get("revision")==unit["id"],"revision mismatch")
            check(saved.get("inventory")==report["inventory"],"inventory mismatch")
            check(saved.get("action")==action,"action mismatch")
        if action=="check":
            report["status"] = "lowered"
        elif action=="prove" and standard is not None:
            stage = "family"
            if profile.declarations:
                stage = "math"
                code,names = measured("proof",obligations,profile,None,None,{},partition=partition)
                (out/"Math.lean").write_text(code,encoding="utf8")
                status,axioms,log = audit_math(partition,report,code,names)
                (out/"math.log").write_text(log,encoding="utf8")
                report.update(math_audit=status,math_module=kernel.digest(code),math_axioms=axioms)
                if status!="accepted":
                    report["math_errors"] = diagnosis.errors(code,log)
                    report["proof_diagnostic"] = log[:2400]
                    report["issue"] = dict(stage=stage,reason=status,
                                           **feedback.failing_math(code,log,profile.declarations))
            if "issue" not in report:
                stage = "family"
                prior = old if shared_policy!="cold" and modules.compatible(old,unit,report.get("declaration_changes")) else None
                proof = measured("proof",family.prove,program,task,reviewed,prior,spec,
                                 annotations=profile if profile.hints else None,
                                 shared_policy=shared_policy,math=modules.bindings(unit),
                                 solves=profile.solves,revision=unit["id"],instance=instance,standard=standard)
                if proof["backend"]=="composition":
                    (out/"Family.lean").write_text(proof["target_source"],encoding="utf8")
                    report["correspondence"] = proof["boundary"]
                report.update(family=proof["program_theorem"],backend=proof["backend"])
                if "target_source" in proof:
                    report["module"] = kernel.digest(proof["target_source"])
                else:
                    report["path_goal"] = proof["all_paths"]["key"]
                if report["family"]=="proved":
                    report["status"] = "family_checked"
                else:
                    report["proof_diagnostic"] = proof.get("log","")[:2400]
                    report["issue"] = dict(stage=stage,reason=proof["status"])
                    if proof.get("failure"):
                        failed = proof["failure"]
                        report["issue"].update(obligation=failed["kind"],source=issue_location(failed["path"],spans),
                                               premises=failed["context"],route=failed["route"])
                        if failed.get("branches"):
                            report["issue"]["branches"] = [dict(b,source=issue_location(
                                b.get("path",failed["path"]),spans)) for b in failed["branches"]]
                    proof["witnesses"] = measured("diagnosis",feedback.witnesses,program,task,load(data[0]) if data else None,
                                                             spans,fuel,limit)
                save(out/"family.json",proof)
        else:
            if profile.blocks:
                stage = "solver"
                try:
                    filled = specialize(profile,spec,task,instance,report,out,solver,timeout_ms,transfer.audit)
                finally:
                    save(out/"requests.json",profile.transcript)
                save(out/"specialized.json",filled)
                program = measured("compile",lower,task.contract.problem,filled)
            if program is not None:
                check(instance is not None,"run requires a data instance")
                for tag in (("before","after") if depth is not None else ("before",)):
                    stage = tag
                    version = program if tag=="before" else replace(program,procedures=(flatten(program,depth),))
                    versions[tag] = measured("execution",execute,version,task,instance,tag,dict(fuel=fuel,limit=limit),
                                            out,report,profile,spans)
                if depth is not None:
                    check(versions["before"][1]["output"]==versions["after"][1]["output"],
                          "expanded output mismatch")
            if action=="run":
                record = versions["before"][1]
                report.update(output=record["output"],status="executed",exit_status=record["status"])
                if record["status"]=="counterexample":
                    report["issue"] = dict(stage="exit",reason="counterexample")
            else:
                stage = "translation"
                check(all(not r["actions"] for _,r in versions.values()),"expected deterministic completion")
                report["instance_goals"] = {}
                code,names = measured("proof",obligations,profile,raw,ir,versions,report["instance_goals"],partition)
                (out/"Replay.lean").write_bytes(code.encode("utf8"))
                stage = "lean"
                status,axioms,log = audit_math(partition,report,code,names)
                (out/"lean.log").write_text(log,encoding="utf8")
                report.update(audit=status,axioms=axioms,module=kernel.digest(code))
                if status=="accepted":
                    states = [d["name"] for d in profile.declarations if d.get("form")=="machine"]
                    if states:
                        report["state_correspondence"] = states
                    folds = [d["name"] for d in profile.declarations if d.get("form")=="inductive"]
                    if folds:
                        report["fold_correspondence"] = folds
                    if action=="evaluate":
                        if hasattr(profile,"fold"):
                            from . import solve_fold
                            stage = "solver"
                            try:
                                solve_fold.execute(profile,code,names,out,report,solver)
                            finally:
                                save(out/"requests.json",report["children"])
                        stage = "evaluation"
                        evaluate(profile,code,names,out,report)
                    elif ir is None:
                        report.update(status="lemmas_checked")
                    else:
                        report.update(status="instance_checked",point=versions["before"][1]["output"]["point"],
                                      objective=versions["before"][1]["exit"]["objective"])
                else:
                    report["math_errors"] = diagnosis.errors(code,log)
                    report["proof_diagnostic"] = log[:2400]
                    report["issue"] = dict(stage=stage,reason=status)
                    report["issue"].update(feedback.failing_math(code,log,profile.declarations))
                    for row in re.findall(r"Replay.lean:(\d+):\d+: error:",log) if profile.blocks else []:
                        text = code.splitlines()[:int(row)]
                        decl = next((t for t in reversed(text) if t.startswith("theorem ")), "")
                        if profile.blocks and decl:
                            name = decl.split()[1]
                            link = re.fullmatch(r"(?:lift|project)([0-9]+)",name)
                            block = (profile.levels[int(link[1])] if link else
                                     (profile.levels or profile.blocks)[-1])
                            report["issue"].update(obligation=name,source=dict(line=block["line"],column=1))
                        match = re.match(r"theorem lemma(\d+) ",decl)
                        if match:
                            d = profile.declarations[int(match[1])]
                            report["issue"].update(lemma=d["name"],source=modules.location(d))
                            break
        if receipt and report["status"]!="open":
            stage = "replay"
            measured("replay",compare_receipt,receipt,out,report)
            check(identity("feedback",load(receipt/"feedback.json"))==
                  identity("feedback",feedback.collect(report,spans,proof)),"feedback mismatch")
    except RecursionError as error:
        report["issue"] = dict(stage=stage,reason=str(error),classification="budget")
    except (OSError,subprocess.SubprocessError,RuntimeError) as error:
        kind = "budget" if isinstance(error,(TimeoutError,subprocess.TimeoutExpired)) else "tool_or_environment"
        report["issue"] = dict(stage=stage,reason=str(error),classification=kind)
    except Diagnostic as e:
        report["issue"] = dict(stage=stage,diagnostic=e.record(),source=issue_location(e.path,spans))
        if hasattr(e,"sites"):
            report["issue"]["sites"] = [dict(path=k,source=issue_location(k,spans)) for k in e.sites]
        if hasattr(e,"chain"):
            source_location = report["issue"]["source"] or dict(line=1,column=1)
            report["issue"]["source"] = dict(source_location,file=e.chain[-1],chain=e.chain)
        if e.code in ("E_FUEL","E_BUDGET"):
            report["issue"]["classification"] = "budget"
    except Unsupported as e:
        report["issue"] = dict(stage=stage,reason=str(e),source=issue_location(e.path,spans))
    except (ValueError,KeyError) as e:
        report["issue"] = dict(stage=stage,reason=str(e))
    if "issue" in report and stage=="solver" and "fold_modules" in report:
        issue = report["issue"]
        issue["source"] = modules.location(profile.declarations[profile.fold["index"]])
        issue["prefix_length"] = len(report["prefixes"])
        if issue.get("reason","").startswith(("Probe","Prefix")):
            issue.setdefault("classification","execution")
    if "issue" in report and stage=="solver" and report.get("children"):
        child = report["children"][-1]
        issue = report["issue"]
        if "diagnostic" not in issue:
            issue.setdefault("source",dict(line=child["line"],column=1))
        if "diagnostic" in issue:
            category = "execution"
        elif "audit" in child:
            category = "child_status" if child["audit"]=="accepted" else "child_proof"
        else:
            category = "solver_or_certificate"
        issue.setdefault("classification",category)
    if "issue" in report:
        report["issue"]["classification"] = diagnosis.classify(report["issue"],proof or {})
        report.update(status="open",family="open")
        if stage=="replay":
            report.pop("correspondence",None)
            report.pop("fold_correspondence",None)
            if action=="evaluate":
                for field in ("state_correspondence","execution_module","evaluation_module","evaluation_axioms","exit_status"):
                    report.pop(field,None)
            report.pop("output",None)
            report.pop("point",None)
            report.pop("objective",None)
    check(inventory()==report["inventory"],"source drift")
    save(out/"feedback.json",feedback.collect(report,spans,proof))
    save(out/"report.json",report)
    return report


def control_result(folder,report,cost):
    """Compare cold evidence, never the cache plan or timing observations."""
    attempts = cost["modules"]["attempts"]
    check(attempts and report.get("revision") and report.get("backend") in (None,"composition")
          and report.get("status") in ("open","lemmas_checked","family_checked","instance_checked")
          and all(a["status"] in ("accepted","open") for a in attempts)
          and attempts[-1]["stage"]=="cold"
          and (report["status"]!="open" or attempts[-1]["status"]=="open"),
          "expected completed mathematical or composition checks")
    common = {k:v for k,v in report.items() if k not in ("math_work","shared_policy")}
    common["budgets"] = cost["budgets"]
    if report.get("backend")=="composition":
        common["family_axioms"] = load(folder/"family.json")["axioms"]
    return common


def compare_shared(raw,source,out,depth=None,*,shared_policy="compare",**options):
    """Run the three policies from one input. Observations never authorize replay."""
    check(shared_policy=="compare" and options.get("previous") and not options.get("receipt"),
          "comparison needs a parent and fresh runs")
    out.mkdir(parents=True)
    rows = {}
    control = None
    for policy in ("cold","batch","isolate"):
        folder = out/policy
        report = study(raw,source,folder,depth,shared_policy=policy,**options)
        cost = load(folder/"cost.json")
        feedback_row = load(folder/"feedback.json")
        check(report.get("parent"),"missing comparison parent")
        common = control_result(folder,report,cost)
        if control is None:
            control = common
        check(common==control,"shared comparison inputs or results disagree")
        rows[policy] = dict(elapsed_ns=cost["elapsed_ns"],modules=cost["modules"],
                            math_hits=feedback_row["math_work"].get("hits",[]),
                            section_hits=feedback_row["work"].get("hits",[]))
    result = dict(schema="orproof.shared-comparison.v1",policies=rows,budgets=control["budgets"],
                  **{k:control[k] for k in ("action","inventory","parent","revision","status")})
    save(out/"comparison.json",result)
    return result
