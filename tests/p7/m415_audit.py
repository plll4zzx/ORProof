"""Read-only language inventory and supplied-answer controls. No research agent is run."""
import argparse
import ast
from collections import Counter, deque
from pathlib import Path
import subprocess
from time import perf_counter_ns

from checks import freeze
from core.math import Diagnostic, identity, load
from core.program import lower, replay, run
from formal import kernel, vector
from frontends.analysis import inputs
from frontends.program import _location, inspect
from frontends.program_text import parse
from tests.p7 import m412_native as native, m4_codegen
from tests.p7.m4_close import inventory
from tests.p7.m415_language import Profile
from tests.p7.research_matrix import check, save

ROOT = freeze.ROOT
SCHEMA = "orproof.infrastructure.audit.v1"


def module(path):
    return path[:-3].replace("/",".").removesuffix(".__init__")


def dependencies(path, tree, known):
    """Resolve local static imports. Dynamic imports and actual reachability are separate."""
    prefix = path[:-3].split("/")[:-1]
    edges = set()
    for node in ast.walk(tree):
        if isinstance(node,ast.Import):
            edges.update(alias.name for alias in node.names)
        elif isinstance(node,ast.ImportFrom):
            parts = prefix[:len(prefix)+1-node.level] if node.level else []
            if node.module:
                parts = [*parts,node.module]
            edges.add(".".join(parts))
            edges.update(".".join([*parts,alias.name]) for alias in node.names)
    return sorted(edges & known)


def routes(start, sources):
    """Shortest static paths to checks, test modules and domain libraries."""
    queue, seen, found = deque([[start]]),{start},{}
    while queue:
        chain = queue.popleft()
        for target in sources[chain[-1]]["imports"]:
            if target in seen:
                continue
            seen.add(target)
            path = chain+[target]
            if target.startswith(("library.","tests.","checks.")):
                found[target] = path
            queue.append(path)
    return found


def census(root=ROOT):
    files,_ = freeze.inventory(root)
    paths = sorted(f for f in files if f.endswith(".py") and not f.startswith("legacy/"))
    known = {module(f) for f in paths}
    sources, programs = {},{}
    for path in paths:
        tree = ast.parse((root/path).read_text(encoding="utf8"),filename=path)
        sources[module(path)] = dict(file=path,digest=files[path],description=ast.get_docstring(tree),
                                     imports=dependencies(path,tree,known),
                                     functions=[n.name for n in tree.body
                                                if isinstance(n,(ast.FunctionDef,ast.ClassDef))])
    # Parse the corpus as text only. No conclusions about types or guarantees here.
    for path in sorted(files):
        if not path.startswith("examples/") or not path.endswith(".orp"):
            continue
        try:
            profile = Profile((root/path).read_text(encoding="utf8"))
            spec,spans = profile.compile()
            ops = Counter()
            for pointer in spans:
                if not pointer or "/body/" not in pointer:
                    continue
                value = spec
                for part in pointer[1:].split("/"):
                    value = value[int(part)] if isinstance(value,list) else value[part]
                ops[value[0]] += 1
            programs[path] = dict(digest=files[path],operations=dict(ops),helpers=len(spec["procedures"]),
                                  declarations=len(profile.declarations),solves=len(profile.solves))
        except Diagnostic as e:
            programs[path] = dict(digest=files[path],diagnostic=e.record())
    roots = ("core.program","frontends.program","frontends.compose","frontends.task",
             "frontends.obligations","frontends.research_session","formal.kernel",
             "tests.p7.m414_study","tests.p7.m414_diagnosis")
    direct = {key:[i for i in entry["imports"] if i.startswith("library.")]
              for key,entry in sources.items() if key.startswith(("frontends.","formal.","core."))}
    return dict(library_imports={k:v for k,v in direct.items() if v},
                python=sources,counts=dict(Counter(f.split("/")[0] for f in paths)),
                paths={k:routes(k,sources) for k in roots},programs=programs)


def known_family(name,data,out):
    """Use only the two repository-reviewed libraries, independent of user input."""
    check(name in ("initialize","credit"),"unknown control")
    ex = ROOT/"examples"
    task,_ = inputs(ex/f"{name}.json",ex/"contracts/family_optimal.json",ex/f"analysis/{name}.json",[])
    source = (ex/f"program/{name}.orp").read_text(encoding="utf8")
    spec,spans = parse(source)
    program = lower(task.contract.problem,spec)
    instance = task.contract.problem.bind(data)
    sample = run(program,task,instance)
    replay(program,task,instance,sample)
    report = inspect(program,task,spans)
    save(out/f"{name}-goals.json",report)
    proof = vector.verify(program,task,[ROOT/"library"/f"{name.title()}.lean"])
    save(out/f"{name}-proof.json",proof)
    # Withhold proof only. This is an interface probe, not a B-group agent run.
    try:
        vector.generate(program,task,[])
    except Diagnostic as err:
        omitted = err.record()
    else:
        omitted = None
    return dict(program=program.id,source=kernel.digest(source),task=task.id,instance=data,
                goals=identity(SCHEMA,report),execution=sample["status"],
                proof=identity(SCHEMA,proof),family=proof["program_theorem"],without_library=omitted)


def evidence_site(index,path):
    blocks = [b for b in index["blocks"] if path==b["path"] or path.startswith(b["path"]+"/")]
    if not blocks:
        return {}
    block = max(blocks,key=lambda b:len(b["path"]))
    return dict(source=block["source"],block=block["block"],procedure=block["procedure"],
                obligations=[g["id"] for g in index["obligations"]
                             if g.get("block")==block["block"] and g.get("procedure")==block["procedure"]])


def locate(error, index):
    if error["code"] in ("E_BUDGET","E_FUEL","E_LIMIT"):
        kind = "budget"
    else:
        kind = "undetermined"
    return dict(stage="interpreter",classification=kind,diagnostic=error,
                **evidence_site(index,error["path"]))


def reference(program, task, fixture, index):
    frames,moves = fixture["frames"],fixture["moves"]
    check(type(frames) is list and frames and type(moves) is list and len(moves)==len(frames)+1
          and all(type(x) is int for x in moves),"one move for each prefix")
    check(all(type(f) is dict and set(f)=={"hits","gaps","costs"} for f in frames)
          and type(frames[0]["hits"]) is list,"invalid feedback frames")
    width = len(frames[0]["hits"])
    check(width>0 and all(1<=m<=width+1 for m in moves[:-1])
          and 0<=moves[-1]<=width+1,"invalid feedback continuation")
    check(1<=width<=64,"feedback width")
    data = dict(n=0,loaded=width,hits=[],gaps=[],costs=[])
    calls = []
    for i,expected in enumerate(moves):
        if i:
            frame = frames[i-1]
            for key,xs in frame.items():
                check(type(xs) is list and len(xs)==width and all(type(x) is int for x in xs),
                      "invalid frame vector")
            data = dict(n=i*width,loaded=width,**{key:data[key]+xs for key,xs in frame.items()})
        case = task.contract.problem.bind(data)
        record = run(program,task,case)
        replay(program,task,case,record)
        if record["status"]!="execution_checked":
            error = record.get("diagnostic") or dict(code="E_EXIT",path="")
            return dict(locate(error,index),prefix=i),calls
        move = record["output"]["point"]["move"]
        if expected!=move:
            return dict(stage="reference",classification="undetermined",prefix=i,
                        actual=move,expected=expected),calls
        calls.append(dict(data=data,record=record,move=move))
    return None,calls


def probe(source,fixture,out):
    """Compare the same typed program and moves at three boundaries. Family remains open."""
    result = dict(source=kernel.digest(source),fixture=identity(SCHEMA,fixture),family="open",
                  status="unresolved",timings_ns={})
    stage = "parse"
    times = result["timings_ns"]
    def timed(key,func,*args):
        start = perf_counter_ns()
        try:
            return func(*args)
        finally:
            times[key] = perf_counter_ns()-start
    try:
        spec,spans = parse(source)
        stage = "lower"
        program,task = timed(stage,native.lab.ctl.compile_policy,source)
        stage = "obligations"
        index = timed(stage,inspect,program,task,spans)
        save(out/"sites.json",index)
        result.update(program=program.id,task=task.id,subjects=identity(SCHEMA,index))
        stage = "reference"
        issue,calls = timed(stage,reference,program,task,fixture,index)
        save(out/"calls.json",calls)
        result["prefixes"] = len(calls)
        if issue:
            if "diagnostic" in issue and "source" not in issue:
                path = issue["diagnostic"]["path"]
                issue["source"] = _location(path,spans)
                for i,helper in enumerate(spec["procedures"]):
                    if path.startswith(f"/procedures/{i}/"):
                        name = helper["name"]
                        sites = {(b["procedure"],b["block"]) for b in index["blocks"]
                                 if b["instruction"][0]=="call" and b["instruction"][1][1]==name}
                        issue.update(procedure=name,obligations=[g["id"] for g in index["obligations"]
                            if (g.get("procedure"),g.get("block")) in sites
                            or (g.get("procedure")==name and g["kind"]=="exit_contract")])
            return dict(result,issue=issue)
        stage = "native_compile"
        engine = timed(stage,native.Native,source)
        check(engine.policy[0].id==program.id,"compiled program drift")
        result["native"] = engine.digest
        stage = "native_execution"
        session = engine.session(calls[0]["data"]["loaded"])
        def consume():
            return [session.send(None)]+[session.send(f) for f in fixture["frames"]]
        moves = timed(stage,consume)
        result["moves"] = moves
        check(moves==fixture["moves"],"different actions")
        stage = "translation"
        text,names = timed(stage,m4_codegen.execution,program,calls)
        code = "import ORProof.Audit\n"+text
        (out/"execution.lean").write_text(code,encoding="utf8")
        stage = "lean"
        status,axioms,log = timed(stage,kernel.audited_module,kernel.ROOT,code,names)
        (out/"execution.log").write_text(log,encoding="utf8")
        result.update(proof=kernel.digest(code),audit=status,axioms=axioms)
        if status=="accepted":
            result["status"] = "trace_checked"
        else:
            result["issue"] = dict(stage=stage,classification="undetermined",status=status)
    except Diagnostic as e:
        error = e.record()
        result["issue"] = dict(stage=stage,classification="undetermined",diagnostic=error)
        if stage!="parse":
            result["issue"]["source"] = _location(error["path"],spans)
    except (subprocess.TimeoutExpired,subprocess.CalledProcessError,OSError) as e:
        result["issue"] = dict(stage=stage,classification="budget" if isinstance(e,subprocess.TimeoutExpired)
                               else "tool_or_environment",reason=str(e))
    except native.Unsupported as e:
        result["issue"] = dict(stage=stage,classification="backend_difference",
                               reason=str(e),**evidence_site(index,e.path))
    except (ValueError,TypeError,KeyError,IndexError) as e:
        # No agent is present. Only attribute a backend discrepancy after reference success.
        if stage=="native_execution" and str(e)=="recursive frame budget":
            return dict(result,issue=dict(stage=stage,classification="budget",reason=str(e)))
        backend = stage in ("native_compile","native_execution","translation")
        result["issue"] = dict(stage=stage,classification="backend_difference" if backend
                               else "undetermined",reason=str(e))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--source",type=Path)
    parser.add_argument("--fixture",type=Path)
    args = parser.parse_args()
    if bool(args.source)!=bool(args.fixture):
        parser.error("provide source and fixture together")
    out = args.output
    out.mkdir(parents=True)
    report = dict(schema=SCHEMA,inventory=inventory(),agent="not_run",acceptance="open")
    def control(name,data):
        try:
            return known_family(name,data,out)
        except Diagnostic as e:
            return dict(family="open",classification="undetermined",diagnostic=e.record())
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError,OSError) as e:
            return dict(family="open",classification="budget" if isinstance(e,subprocess.TimeoutExpired)
                        else "tool_or_environment",reason=str(e))

    base = ROOT/"examples/p7/audit"
    if not args.source:
        listing = census()
        save(out/"census.json",listing)
        report["census"] = identity(SCHEMA,listing)
        report["controls"] = {name:control(name,data) for name,data in
                              (("initialize",dict(n=3)),("credit",dict(n=2,w=[dict(rat=[2,3]),1])))}
    source = (args.source or base/"memory.orp").read_text(encoding="utf8")
    fixture = load(args.fixture or base/"memory.json")
    report["trace"] = probe(source,fixture,out)
    check(report["inventory"]==inventory(),"inventory drift")
    save(out/"report.json",report)
    print(identity(SCHEMA,report))
    ok = all(c["family"]=="proved" and c["execution"]=="execution_checked"
             and (c["without_library"] or {}).get("path")=="/library"
             for c in report.get("controls",{}).values())
    return 0 if ok and report["trace"]["status"]=="trace_checked" else 2


if __name__=="__main__":
    raise SystemExit(main())
