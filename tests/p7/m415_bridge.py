"""Generate instance obligations, with independent decoding and replay by the frozen Lean stack."""
import argparse
import re
import subprocess
from dataclasses import replace
from hashlib import sha256
from pathlib import Path

from core import semantics
from core.analysis import declare_analysis
from core.math import Diagnostic, identity, load
from core.program import lower, replay, run
from core.wire import REPORT
from formal import expected, kernel, stack_machine
from frontends.program import _location
from tests.p7.m415_inline import DEPTH, Unsupported, flatten
from tests.p7.m415_language import Profile
from tests.p7.m4_close import inventory
from tests.p7.research_matrix import check, save

ROOT = kernel.ROOT.parent
SCHEMA = "orproof.dependent-program.v1"


def literal(data):
    return expected.literal(REPORT.encode(data,"/stack").decode())


def obligations(profile, raw, ir, versions):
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
        host.theorem(name,statement)
        names.append(name)

    if ir is not None:
        data("target","Task","readTask "+expected.literal(raw.decode("ascii")))
    for i,d in enumerate(profile.declarations):
        args = " ".join(f"(x{j} : Int)" for j in range(len(d["params"])))
        if d["kind"]=="lemma":
            statement = ("∀ "+args+", " if args else "")+d["rhs"]
            proof = ["by"]
            if args:
                proof.append("  intro "+" ".join(f"x{j}" for j in range(len(d["params"]))))
            if d["use"]:
                use = d["use"]
                proof.append(f'  have prior := lemma{use["index"]} '+" ".join(use["arguments"]))
            proof.append("  first | assumption | omega")
            theorem(f"lemma{i}",statement,"\n".join(proof))
        else:
            kind = "Int" if d["kind"]=="define" else "Prop"
            lines.append(f'def term{i} {args} : {kind} := {d["rhs"]}')

    if ir is None:
        check(host.goals,"no lemma declarations")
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
    theorem("correspondence",f"ExecutionBridge.Agree beforeSource afterSource {cells}",
            "ExecutionBridge.compare beforeRun afterRun (by decide +kernel) (by decide +kernel)")
    # Split list shape only. omega proves the universally quantified integer bound.
    split = []
    for j in range(len(answer)):
        split.extend(["  cases tail with", "  | nil => simp [target,inside] at h",f"  | cons x{j} tail =>"])
    cases = "\n".join("  "*(i//3)+line for i,line in enumerate(split))
    indent = "  "*len(answer)
    value = versions["before"][1]["exit"].get("objective")
    check(type(value) is int,"expected integer objective")
    theorem("original",f"Claim target recovered ({value} : Int)",f"""by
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
{indent}    <;> omega""")
    lines.extend(f"run_cmd ORProof.audit `{n}" for n in names)
    return host.attach("\n".join(lines)+"\n",names)


def issue_location(path,spans):
    if path.startswith("/line/"):
        parts = path.split("/")
        return dict(line=int(parts[2]),column=1)
    return _location(path,spans)


def study(raw,source,out,depth=DEPTH):
    out.mkdir(parents=True)
    report = dict(inventory=inventory(),source=kernel.digest(source),
                  input=sha256(raw).hexdigest() if raw is not None else None,
                  schema=SCHEMA,agent="not_run",status="open",family="open",native_refinement="open",
                  depth=depth,versions={})
    spans = {}
    try:
        stage = "parse"
        profile = Profile(source)
        spec,spans = profile.compile()
        save(out/"program.json",spec)
        report.update(declarations=profile.declarations,solves=profile.solves,lowered=identity(SCHEMA,spec))
        versions,ir = {},None
        if raw is not None:
            stage = "task"
            ir = semantics.lower(raw)
            analysis = load(ROOT/"examples/analysis/offline.json")
            analysis["computation"]["observations"] = {}
            task = declare_analysis(ir.contract,analysis)
            report.update(task=task.id,instance=ir.instance.id)
            stage = "lower"
            program = lower(ir.instance.problem,spec)
            for tag in ("before","after"):
                stage = tag
                version = program if tag=="before" else replace(program,procedures=(flatten(program,depth),))
                record = run(version,task,ir.instance,limit=1)
                replay(version,task,ir.instance,record,limit=1)
                save(out/(tag+".json"),record)
                report["versions"][tag] = dict(program=version.id,steps=len(record["trace"]),
                                                record=identity(SCHEMA,record),exit=record.get("exit"))
                if "diagnostic" in record:
                    error = record["diagnostic"]
                    path = error["path"]
                    if record["trace"] and tag=="before":
                        event = record["trace"][-1]
                        proc = next(p for p in program.procedures if p.name==event["procedure"])
                        site = proc.blocks[event["block"]].path
                        if site in profile.solves:
                            spans[path] = spans[site]
                    if path.endswith("/limit"):
                        raise Diagnostic("E_BUDGET",path,"more recursive frames",depth)
                    raise Diagnostic(error["code"],path,error["expected"],error["actual"])
                check("output" in record and not record["actions"],"expected deterministic completion")
                versions[tag] = version,record
        stage = "translation"
        code,names = obligations(profile,raw,ir,versions)
        (out/"Replay.lean").write_text(code,encoding="utf8")
        stage = "lean"
        status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
        (out/"lean.log").write_text(log,encoding="utf8")
        report.update(audit=status,axioms=axioms,module=kernel.digest(code))
        if status=="accepted":
            if ir is None:
                report.update(status="lemmas_checked")
            else:
                report.update(status="instance_checked",point=versions["before"][1]["output"]["point"],
                              objective=versions["before"][1]["exit"]["objective"])
        else:
            report["issue"] = dict(stage=stage,reason=status)
            for row in re.findall(r"Replay.lean:(\d+):",log):
                text = code.splitlines()[:int(row)]
                decl = next((t for t in reversed(text) if t.startswith("theorem ")), "")
                match = re.match(r"theorem lemma(\d+) ",decl)
                if match:
                    d = profile.declarations[int(match[1])]
                    report["issue"].update(lemma=d["name"],source=dict(line=d["line"],column=1))
                    break
    except (OSError,subprocess.SubprocessError) as error:
        kind = "budget" if isinstance(error,subprocess.TimeoutExpired) else "tool_or_environment"
        report["issue"] = dict(stage=stage,reason=str(error),classification=kind)
    except Diagnostic as e:
        report["issue"] = dict(stage=stage,diagnostic=e.record(),source=issue_location(e.path,spans))
    except Unsupported as e:
        report["issue"] = dict(stage=stage,reason=str(e),source=issue_location(e.path,spans))
    except (ValueError,RecursionError) as e:
        report["issue"] = dict(stage=stage,reason=str(e))
    check(inventory()==report["inventory"],"source drift")
    save(out/"report.json",report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--task",type=Path)
    mode.add_argument("--lemmas-only",action="store_true")
    for key in ("program","output"):
        parser.add_argument("--"+key,type=Path,required=True)
    parser.add_argument("--depth",type=int,default=DEPTH)
    args = parser.parse_args()
    report = study(args.task.read_bytes() if args.task else None,args.program.read_text(encoding="utf8"),args.output,args.depth)
    print(report.get("issue",report["status"]))
    return 0 if report["status"] in ("instance_checked","lemmas_checked") else 2


if __name__=="__main__":
    raise SystemExit(main())
