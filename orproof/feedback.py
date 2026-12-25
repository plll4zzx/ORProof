"""Evidence projection for repair. A concrete witness never grants a family proof."""
import re
from core.agent_worker import _case
from core.math import Diagnostic, identity
from frontends.program import _location
from .modules import location, declaration_keys
from . import diagnosis


def witnesses(program,task,raw,spans,fuel,limit):
    p = task.contract.problem
    if raw is not None:
        candidates = [raw]
    elif len(p.params)==1 and p.params[0].kind in ("Nat","Int"):
        key = p.params[0].name
        candidates = [{key:i} for i in range(13)]
    else:
        return []
    for data in candidates:
        try:
            instance = p.bind(data)
        except Diagnostic:
            continue
        row = _case(task,program,instance,data,dict(paths=64,fuel=fuel,limit=limit))
        w = row.get("witness")
        if w and w["status"] in ("counterexample","execution_error"):
            return [dict(w,location=_location(w["source"] or "",spans))]
    return []


def update_site(d,j):
    source = location(d)
    if j==len(d["steps"]):
        return dict(step="length",source=source)
    step = d["steps"][j]
    source.update(line=step["line"],column=step["column"])
    site = dict(step=step["operation"],source=source)
    if "field" in step:
        site["field"] = step["field"]
    return site


def failing_math(code,log,declarations):
    lines = code.splitlines()
    for row in re.findall(r"Replay.lean:(\d+):\d+: error:",log):
        for pos in range(int(row)-1,-1,-1):
            line = lines[pos]
            if not line or line[0].isspace():
                continue
            match = re.match(r"(?:theorem lemma|theorem stateEq|theorem foldEq|theorem updateEq|def updates|def term|structure Obj|inductive Data|def reduce)(\d+)(?:_(\d+))? ",line)
            if not match:
                break
            d = declarations[int(match[1])]
            source = location(d)
            result = {"lemma" if d["kind"]=="lemma" else "definition":d["name"],"source":source}
            if line.startswith("theorem stateEq"):
                result["obligation"] = "stateEq"+match[1]
                errors = diagnosis.errors(code,log)
                for j in range(len(d["steps"])+1):
                    name = f"updateEq{match[1]}_{j}"
                    if name in errors:
                        result["first_update"] = dict(obligation=name,**update_site(d,j))
                        break
            if line.startswith("theorem foldEq"):
                result["obligation"] = "foldEq"+match[1]
            if line.startswith("theorem updateEq"):
                j = int(match[2])
                result["obligation"] = f"updateEq{match[1]}_{j}"
                result.update(update_site(d,j))
            for step in d.get("steps",[]):
                if step.get("offset")==int(row)-1-pos:
                    source.update(line=step["line"],column=step["column"])
                    result["step"] = step["operation"]
            return result
    return {}


def declaration_changes(old,new):
    # Ignore line movements. Include the dependency closure, even when two
    # functions happen to expand to the same expression at one call site.
    before,after = declaration_keys(old),declaration_keys(new)
    return [dict(name=k,before=before.get(k),after=after.get(k),
                 change="added" if k not in before else "removed" if k not in after else
                 "unchanged" if before[k]==after[k] else "changed")
            for k in sorted(before.keys()|after.keys())]


def collect(report,spans,proof):
    issue = report.get("issue")
    rows = []
    graph = {}
    declarations = report.get("declarations",[])
    ids = declaration_keys(declarations)
    math_work = report.get("math_work",{})
    for i,d in enumerate(declarations):
        label = "math."+d["name"]
        deps = ["math."+n for n in d["dependencies"]]
        key = ids[d["name"]]
        ok = report.get("math_audit")=="accepted" or report.get("audit")=="accepted"
        name = "lemma"+str(i)
        diagnostics = report.get("math_errors",{})
        status,blocked = diagnosis.state(name,deps,graph,diagnostics,
                report.get("math_axioms",report.get("axioms",{})),ok)
        if d["kind"]!="lemma":
            status = "checked_definition" if ok else "definition"
            if issue and issue.get("definition")==d["name"]:
                status = "direct_failure"
        graph[label] = dict(key=key,reused=d["name"] in math_work.get("hits",[]),depends=deps,status=status,blocked_by=blocked,source=location(d))
        if d["kind"]=="lemma":
            rows.append(dict(kind="lemma",name=d["name"],goal=d["rhs"],parameters=d["params"],
                             premises=[d["premise"]] if d["premise"] else [],binders=d["binders"],
                             dependencies=d["dependencies"],steps=d.get("steps",[]),errors=diagnostics.get(name,[]),
                             **graph[label]))
    for name,statement in report.get("instance_goals",{}).items():
        site = dict(source=_location("",spans))
        match = re.fullmatch(r"(updateEq|stateEq|foldEq)(\d+)(?:_(\d+))?",name)
        if match:
            d = declarations[int(match[2])]
            site = dict(source=location(d),definition=d["name"],
                        errors=report.get("math_errors",{}).get(name,[]))
            if match[1]=="updateEq":
                site.update(update_site(d,int(match[3])))
        rows.append(dict(kind=name,goal=statement,premises=[],**site,
                         reused=False,status="proved" if report.get("audit")=="accepted" else "open",
                         key=identity("instance.goal",[report["revision"],name,statement])))
    work = proof.get("work",{})
    for g in proof.get("goals",proof.get("graph",{}).get("nodes",[])):
        rows.append(dict(kind=g.get("kind",g.get("name")),key=g.get("key",g.get("id")),
                         goal=g.get("proposition",g.get("formula")),premises=g.get("context",[]),
                         path=g["path"],source=_location(g["path"],spans),route=g.get("route",[]),
                         status=g.get("status",proof.get("program_theorem","open")),
                         reused=g.get("label") in work.get("hits",[])))
        if proof.get("backend")=="paths":
            row = rows[-1]
            label = g["label"]
            state = "direct_failure" if g["status"]=="open" else (
                "missing_input" if g["status"]=="blocked" else g["status"])
            graph[label] = dict(key=g["key"],depends=[],blocked_by=[],status=state,source=row["source"])
        if proof.get("backend")=="composition":
            row = rows[-1]
            name = g["kind"]
            branches = []
            for part in g["branches"]:
                route = [dict(path=k,source=_location(k,spans)) for k in part.get("route",[])]
                branches.append(dict(part,steps=route,source=_location(part.get("path",g["path"]),spans)))
            deps = g["depends"]+["math."+n for n in g.get("math",[])]
            graph[name] = dict(key=g["key"],depends=deps,blocked_by=g["blocked_by"],
                               section=g.get("section"),contracts=g.get("contracts",[]),
                               status=g["status"],source=row["source"])
            row.update(depends=deps,blocked_by=g["blocked_by"],branches=branches,
                       owner=_location(g["owner"],spans),errors=g["errors"],reused=name in work.get("hits",[]),
                       sites=[dict(path=k,source=_location(k,spans)) for k in g["route"]])
    if proof.get("backend")=="paths":
        root = proof["all_paths"]
        deps = root["dependencies"]
        blocked = [k for k in deps if graph[k]["status"]!="proved"]
        graph["checkedPaths"] = dict(key=root["key"],depends=deps,blocked_by=blocked,
                                     status="blocked" if blocked else root["status"],source=_location("",spans))
    todo = [row["key"] for row in rows if row["status"] not in ("proved","locally_audited")]
    return dict(schema="orproof.feedback.v1",action=report["action"],pending=todo,
                proof_graph=graph,classification=diagnosis.classify(issue,proof),
                direct=[k for k,v in graph.items() if v["status"]=="direct_failure"],
                blocked=[k for k,v in graph.items() if v["status"]=="blocked"],
                unknown=[k for k,v in graph.items() if v["status"]=="unknown"],
                math_work=math_work,bindings=proof.get("bindings"),declaration_changes=report.get("declaration_changes",[]),
                rerun=dict(action=report["action"],previous_revision=report.get("revision")),
                diagnostics=report.get("proof_diagnostic"),revision=report.get("revision"),status=report["status"],
                stage=issue and issue["stage"],issue=issue,goals=rows,backend=proof.get("backend"),
                witnesses=proof.get("witnesses",[]),changes=proof.get("changes",[]),
                cold_checked=proof.get("cold_checked",False),work=work,cold_work=proof.get("cold_work"),
                boundary=proof.get("boundary",proof.get("trust",{})))
