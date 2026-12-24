"""Evidence projection for repair. A concrete witness never grants a family proof."""
import re
from core.agent_worker import _case
from core.math import Diagnostic, identity
from frontends.program import _location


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


def failing_math(code,log,declarations):
    for row in re.findall(r"Replay.lean:(\d+):\d+: error:",log):
        lines = code.splitlines()[:int(row)]
        header = next((s for s in reversed(lines) if s.startswith("theorem ")), "")
        match = re.match(r"theorem lemma(\d+) ",header)
        if match:
            d = declarations[int(match[1])]
            return dict(lemma=d["name"],source=dict(line=d["line"],column=1))
    return {}


def declaration_changes(old,new):
    # Ignore line movements. Include the dependency closure, even when two
    # functions happen to expand to the same expression at one call site.
    def keys(rows):
        result = {}
        for row in rows:
            deps = [result[k] for k in row.get("dependencies",[])]
            result[row["name"]] = identity("declaration",[
                {k:v for k,v in row.items() if k!="line"},deps])
        return result
    before,after = keys(old),keys(new)
    return [dict(name=k,before=before.get(k),after=after.get(k),
                 change="added" if k not in before else "removed" if k not in after else
                 "unchanged" if before[k]==after[k] else "changed")
            for k in sorted(before.keys()|after.keys())]


def collect(report,spans,proof):
    issue = report.get("issue")
    rows = []
    for d in report.get("declarations",[]):
        if d["kind"]!="lemma":
            continue
        ok = report.get("math_audit")=="accepted" or report.get("audit")=="accepted"
        rows.append(dict(kind="lemma",name=d["name"],goal=d["rhs"],parameters=d["params"],
                         premises=[d["premise"]] if d["premise"] else [],binders=d["binders"],
                         dependencies=d["dependencies"],source=dict(line=d["line"],column=1),
                         status="proved" if ok else "open",reused=False,key=identity("math.goal",d)))
    for name,statement in report.get("instance_goals",{}).items():
        rows.append(dict(kind=name,goal=statement,premises=[],source=_location("",spans),
                         reused=False,status="proved" if report.get("audit")=="accepted" else "open",
                         key=identity("instance.goal",[report["revision"],name,statement])))
    work = proof.get("work",{})
    for g in proof.get("goals",proof.get("graph",{}).get("nodes",[])):
        rows.append(dict(kind=g.get("kind",g.get("name")),key=g.get("key",g.get("id")),
                         goal=g.get("proposition",g.get("formula")),premises=g.get("context",[]),
                         path=g["path"],source=_location(g["path"],spans),route=g.get("route",[]),
                         status=g.get("status",proof.get("program_theorem","open")),
                         reused=g.get("label") in work.get("hits",[])))
    todo = [row["key"] for row in rows if row["status"]!="proved"]
    return dict(schema="orproof.feedback.v1",action=report["action"],pending=todo,
                bindings=proof.get("bindings"),declaration_changes=report.get("declaration_changes",[]),
                rerun=dict(action=report["action"],previous_revision=report.get("revision")),
                diagnostics=report.get("proof_diagnostic"),revision=report.get("revision"),status=report["status"],
                stage=issue and issue["stage"],issue=issue,goals=rows,backend=proof.get("backend"),
                witnesses=proof.get("witnesses",[]),changes=proof.get("changes",[]),
                cold_checked=proof.get("cold_checked",False),work=work,cold_work=proof.get("cold_work"),
                boundary=proof.get("boundary",proof.get("trust",{})))
