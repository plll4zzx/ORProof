"""Explain an audit. No diagnostic or dependency edge authorizes a theorem."""
import re

from core.math import identity
from formal import kernel

ERROR = re.compile(r"^Replay\.lean:(\d+):(\d+): error: (.*?)(?=^Replay\.lean:|^ORPROOF_AXIOMS |\Z)",re.M|re.S)


def errors(code,log):
    """Bind errors to generated declarations, never to an adjacent audit command."""
    owners = {}
    name = None
    for n,line in enumerate(code.splitlines(),1):
        if line and not line[0].isspace():
            m = re.match(r"theorem (\w+) ",line)
            name = m[1] if m else None
        owners[n] = name
    result = {}
    for line,column,text in ERROR.findall(log):
        target = owners.get(int(line))
        if target:
            result.setdefault(target,[]).append(dict(line=int(line),column=int(column),message=text.strip()))
    return result


def cases(messages):
    for error in messages:
        text = error["message"]
        if not text.startswith("unsolved goals"):
            continue
        pieces = re.split(r"^case (\S+)\s*\n",text[len("unsolved goals"):],flags=re.M)
        for label,body in zip(["",*pieces[1::2]],pieces[::2]):
            hypotheses,sep,goal = body.partition("⊢")
            if sep:
                yield dict(case=label,hypotheses=hypotheses.strip(),target=goal.strip(),
                           lean_line=error["line"],lean_column=error["column"])


def selection(tags,count,fallback):
    """Decode the nested test/both tree built by formal.family_cost.alternatives."""
    for i in range(count):
        if not tags or tags[0] not in ("left","right"):
            return None
        if tags.pop(0)=="right":
            continue
        if i==count-1:
            return i
        # An enabled arm is used alone or paired with the remaining arms.
        if not tags or tags[0] not in ("left","right"):
            return None
        if tags.pop(0)=="right":
            return i
        if not tags or tags[0] not in ("left","right"):
            return None
        if tags.pop(0)=="left":
            return i
        fallback = False
    return count if fallback else None


def locate(gen,index,label):
    """Follow the conjunction tags of FamilyCost.wp. Stop at ambiguous splits."""
    tags = label.split(".")
    site = list(gen.cuts.values())[index]
    if not tags or tags.pop(0)!="right":
        return {}
    route,actions = [],[]
    def point(block,phase):
        return dict(path=block.path,phase=phase,route=route.copy(),actions=actions.copy())
    if site.pc>=0:
        loop = site.proc.blocks[site.pc]
        route.append(loop.path)
        if not tags or tags[0] not in ("left","right"):
            return point(loop,"loop")
        if tags.pop(0)=="right":
            return point(loop,"loop_exit")
    node = gen.traces[index]
    while node:
        b,children = node
        route.append(b.path)
        if b.op=="return":
            return point(b,"return_postcondition")
        if b.op=="choose":
            count = b.args[1].value
            chosen = selection(tags,count,b.args[4])
            if chosen is None or chosen>=len(children):
                return point(b,"choice")
            actions.append(dict(path=b.path,arm=chosen if chosen<count else "fallback"))
            node = children[chosen]
            continue
        if b.op in ("if","assert"):
            if not tags or tags[0] not in ("left","right"):
                return point(b,"branch")
            arm = int(tags.pop(0)=="right")
            if arm>=len(children):
                return point(b,"assertion")
            node = children[arm]
            continue
        if b.op in ("call","while"):
            recursive = not children or (b.op=="call" and b.args[3])
            if recursive and (not tags or tags.pop(0)!="left"):
                return point(b,"rank")
            if not tags or tags.pop(0)!="right":
                return point(b,"invariant" if b.op=="while" else "call_precondition")
            if not tags or tags.pop(0)!="right":
                return point(b,"call_budget")
            if not children:
                return point(b,"loop_preservation")
        node = children[0] if len(children)==1 else None
    return {}


def state(name,deps,rows,diagnostics,axioms,accepted):
    if accepted:
        return "proved",[]
    if name in diagnostics:
        return "direct_failure",[]
    blocked = [d for d in deps if rows[d]["status"] in ("direct_failure","blocked")]
    if blocked and "sorryAx" in axioms.get(name,[]):
        return "blocked",blocked
    pair = [name,"host_"+name]
    if kernel.valid_audit(pair,{n:axioms.get(n) for n in pair}):
        return "locally_audited",[]
    return "unknown",[]


def explain(comp,code,log,axioms,accepted):
    diagnostics = errors(code,log)
    order = re.findall(r"^theorem (\w+) :",code,re.M)
    cuts = ["cut"+str(c.index) for c in comp.sites]
    graph = dict(localCuts=cuts,familyBound=["localCuts","entryValid"],
                 solverOptimal=["localCuts"],executionFamily=["segments","familyBound"])
    rows = {}
    for name in order:
        if name.startswith(("host_","lemma")) or "host_"+name not in order:
            continue
        item = comp.goals.get(name)
        if item is None:
            statement = comp.statements[name]
            item = dict(kind=name,path="",proposition=statement,context=[],route=[])
        deps = graph.get(name,[])
        status,blocked = state(name,deps,rows,diagnostics,axioms,accepted)
        messages = diagnostics.get(name,[])
        parts = list(cases(messages))
        match = re.fullmatch("cut([0-9]+)",name)
        owner = item["path"]
        section = re.fullmatch(r"(?:cut|requires)([0-9]+)(?:_[0-9]+)?",name)
        if section:
            i = int(section[1])
            item["section"] = i
            item["math"] = sorted({n for refs in comp.references[i].values() for n in refs}|comp.proof_refs.get(i,set()))
            item["contracts"] = sorted({i}|{j for k,j in comp.gen.edges if k==i})
        if match:
            index = int(match[1])
            for part in parts:
                part.update(locate(comp.gen,index,part["case"]))
            calls = sorted({p for (i,_),paths in comp.gen.edges.items() if i==index for p in paths})
            item["route"] = calls
            if parts and len({p.get("path") for p in parts})==1 and "path" in parts[0]:
                item["path"] = parts[0]["path"]
        if name in comp.keys:
            key = comp.keys[name]
        else:
            key = identity("composition.aggregate",[comp.revision,name,item["proposition"]])
        rows[name] = dict(item,key=key,owner=owner,depends=deps,blocked_by=blocked,status=status,
                          errors=messages,branches=parts)
    return list(rows.values())


def bindings(comp):
    """Map generated input and store projections back to typed source names."""
    procedures = []
    for i,proc in enumerate(comp.procs):
        params = comp.spec["procedures"][i-1]["params"] if i else []
        slots = {slot:name for (slot,_),(name,_) in zip(proc.params,params,strict=True)}
        for b in proc.blocks:
            if b.op not in ("state","let","call"):
                continue
            term = comp.spec
            for part in b.path.split("/")[1:]:
                term = term[int(part)] if isinstance(term,list) else term[part]
            slots[b.args[0]] = term[1]
        procedures.append(dict(name=proc.name,slots={"v"+k[1:]:v for k,v in slots.items()},
                               sections=[c.index for c in comp.sites if c.proc is proc]))
    return dict(inputs={"p.i"+str(i):name for i,name in enumerate(comp.gen.inputs)},
                procedures=procedures)


def classify(issue,proof):
    if not issue:
        return None
    if issue.get("classification"):
        return issue["classification"]
    code = issue.get("diagnostic",{}).get("code")
    stage = issue["stage"]
    if issue.get("diagnostic",{}).get("path")=="/potential" and code=="E_PROOF":
        return "potential_search"
    if code in ("E_EVIDENCE","E_KERNEL"):
        return "audit"
    if code in ("E_ENCODING","E_CAPABILITY"):
        return "unsupported"
    if code=="E_BACKEND":
        return "tool_or_environment"
    if stage in ("replay","revision"):
        return "evidence"
    if stage=="parse" and issue.get("diagnostic",{}).get("path","").startswith("/data/"):
        return "input"
    if code=="E_INVARIANT":
        return "missing_annotation"
    if any(w.get("status")=="counterexample" for w in proof.get("witnesses",[])):
        return "counterexample"
    if any(w.get("status")=="execution_error" for w in proof.get("witnesses",[])):
        return "execution"
    if stage in ("math","family","lean"):
        if issue.get("reason") in ("forbidden_axiom","incomplete_audit","unknown"):
            return "audit"
        if issue.get("reason")=="lean_error":
            return "lean_error"
        return "proof_open" if issue.get("reason")=="open" or issue.get("obligation") else "undetermined"
    return {"parse":"syntax","lower":"typing","task":"input"}.get(stage,"undetermined")
