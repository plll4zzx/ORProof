"""Reuse only regenerated parent cuts. Lean rechecks each use at its full type."""
from pathlib import Path
from tempfile import TemporaryDirectory

from core.math import Diagnostic, identity
from core.program import lower
from formal import kernel
from formal.family_parts import Session
from . import revisions
from .modules import bindings
from .cost import compilation

OPTIONS = """open ORProof.FamilyCost ORProof.ScalarExecution
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false
"""


def math_dependencies(comp,site,reach):
    """Include the traversed body and the contracts read at its boundaries."""
    paths = {"*"}
    stack = [comp.gen.traces[site.index]]
    while stack:
        block,children = stack.pop()
        paths.add(block.path)
        stack.extend(children)
    for j in reach:
        target = comp.sites[j]
        path = comp.path(target)
        paths.add(path)
        if target.pc<0:
            paths.update(k for k in comp.math if k.startswith(
                (path+"/requires/",path+"/ensures/",path+"/decreases")))
    return {k:comp.math[k] for k in sorted(paths & comp.math.keys())}


def capture(comp):
    # These are the generator's structured chunks, before any source literal,
    # trial, or host declaration is attached. Only body and the site contracts
    # are specialized. The root retains every original host expectation.
    chunks = comp.chunks
    comp.header = "import ORProof.Expected\n"+"".join(chunks[:4])
    definitions = chunks[4:9]
    defaults = dict(body="Code.stuck",before="True",after="fun _ => True",budget="0")
    if [v.split()[1] for v in definitions]!=[*defaults,"specification"]:
        raise ValueError("unexpected family definitions")
    comp.slices,comp.keys,comp.references = {},{},{}
    for c in comp.sites:
        i = c.index
        reach = {i}|{j for k,j in comp.gen.edges if k==i}
        ns = "Section"+str(i)
        pieces = ["namespace "+ns+"\n"]
        for name,chunk in zip(defaults,definitions):
            lines = chunk.rstrip().splitlines(keepends=True)
            lines[-1] += "\n"
            if len(lines)!=len(comp.sites)+1:
                raise ValueError("unexpected family cases")
            pieces.append(lines[0])
            for j,line in enumerate(lines[1:]):
                prefix = f"  | Site.c{j} s => "
                if not line.startswith(prefix):
                    raise ValueError("unexpected family site")
                needed = j==i if name=="body" else j in reach
                pieces.append(line if needed else prefix+defaults[name]+"\n")
        pieces.append(definitions[-1])
        local = {}
        for chunk in chunks:
            if chunk.startswith((f"theorem cut{i} :",f"theorem requires{i}_")):
                name = chunk.split()[1]
                local[name] = chunk
                pieces.append(chunk)
        pieces.append("end "+ns+"\n")
        text = "".join(pieces)
        refs = comp.references[i] = math_dependencies(comp,c,reach)
        key = identity("cut.section.v2",[kernel.digest(comp.header),text,refs])
        for name in local:
            comp.keys[name] = identity("cut.goal.v1",[key,name])
        comp.slices[i] = (key,ns,text,local)


class Parts:
    def __init__(self):
        self.parts = []

    def add(self,stage,code,names):
        key = kernel.digest(code)
        self.parts.append((dict(stage=stage,key=key,declarations=names),code))
        return key

    def modules(self,*args):
        yield from self.parts


def incremental(comp,old,task,code,names,version,policy):
    # Never import prior evidence. Re-lower syntax against today's contract.
    typed = old.get("typed")
    if not typed or typed["task"]!=task.id or kernel.transport.get() is not None:
        return {}
    program = lower(task.contract.problem,old["syntax"])
    if program.id!=typed["program"]:
        raise ValueError("previous program mismatch")
    try:
        parent = type(comp)(program,task,old["solves"],None,old["syntax"],bindings(old))
        parent.gen.generate(parts=parent)
    except Diagnostic:
        return {}
    common = [i for i,(key,*_) in comp.slices.items()
              if i in parent.slices and parent.slices[i][0]==key]
    work = dict(hits=[],sections=[],changed=sorted(set(comp.slices)-set(common)))
    if not common:
        return dict(work=work)
    if not code.startswith(parent.header):
        raise ValueError("incompatible module header")
    candidates = {i:([],[parent.slices[i][1]+"."+n for n in parent.slices[i][3]]) for i in common}

    def project(selected):
        root = code[len(parent.header):]
        seed = parent.header
        declared,hits = [],[]
        for i in selected:
            _,ns,text,local = parent.slices[i]
            seed += text
            for name,chunk in local.items():
                qualified = ns+"."+name
                hits.append(name)
                declared.append(qualified)
                if root.count(chunk)!=1:
                    raise ValueError("missing cut declaration")
                root = root.replace(chunk,chunk.split(" := by\n",1)[0]+" := "+qualified+"\n")
        seed += "".join(f"run_cmd ORProof.audit `{n}\n" for n in declared)
        return seed,declared,OPTIONS+root,names,hits

    result = compare("composition",task.id,version,code,names,work,candidates,project,policy,
                     {i:comp.slices[i][0] for i in common})
    work["sections"] = [i for i in common if f"cut{i}" in work["hits"]]
    return result


class ObservedSession(Session):
    """Keep rejected audit rows as scheduling hints only. Session owns all seals."""
    def _compile(self,key,root,source,names):
        result = compilation(self.domain,self.stage,source,super()._compile,key,root,source,names)
        self.hints = result[1]
        return result


def independent(candidates,hints):
    # Declarations are topologically ordered. Each projected cut is self-contained.
    selected = {}
    for name,(deps,expected) in candidates.items():
        if not all(dep in selected for dep in deps):
            continue
        if expected and not kernel.valid_audit(expected,{n:hints.get(n) for n in expected}):
            continue
        selected[name] = deps
    # Avoid a retry solely for definitions used only by a rejected branch.
    dependencies = {d for deps,_ in candidates.values() for d in deps}
    needed = set()
    for name in reversed(list(selected)):
        if candidates[name][1] or name not in dependencies or name in needed:
            needed.update(selected[name])
        else:
            del selected[name]
    return list(selected)


def compare(domain,subject,version,code,names,work,candidates,project,policy,dependencies):
    selected = list(candidates)
    work["attempts"] = []
    saved = revisions.previous(domain)
    if saved and all(n in candidates for n in saved.selection):
        # Reproject today's root around the same independent branch. Newly
        # eligible declarations stay in the root and are checked normally.
        retained = list(saved.selection)
        seed,declared,root,remaining,hits = project(retained)
        scope = revisions.binding(domain,version,kernel.digest(seed),declared,
                                  [[n,dependencies[n]] for n in retained])
        if saved.binding==scope:
            work["excluded"] = [n for n in selected if n not in retained]
            return attempt(domain,subject,version,code,seed,declared,root,remaining,
                           names,hits,work,"retained",retained,scope,saved)[0]
    for stage in ("shared","isolated"):
        seed,declared,root,remaining,hits = project(selected)
        scope = revisions.binding(domain,version,kernel.digest(seed),declared,
                                  [[n,dependencies[n]] for n in selected])
        result,hints = attempt(domain,subject,version,code,seed,declared,root,remaining,
                               names,hits,work,stage,selected,scope)
        if hints is None or policy=="batch" or stage=="isolated":
            return result
        survivors = independent(candidates,hints)
        work["excluded"] = [n for n in selected if n not in survivors]
        if not survivors or survivors==selected:
            return result
        selected = survivors


def attempt(domain,subject,version,code,seed,declared,root,remaining,names,hits,work,stage,selected,scope,saved=None):
    parts = Parts()
    key = parts.add("shared",seed,declared)
    root = "import Part"+key+"\n"+root
    with TemporaryDirectory() as directory:
        session = (revisions.restore(saved,Path(directory),key) if saved else
                   ObservedSession(Path(directory),domain+".v1"))
        session.domain,session.stage,session.hints = domain,stage,{}
        record = dict(stage=stage,key=key,submitted_bytes=0 if saved else len(seed.encode()),candidates=hits)
        work["attempts"].append(record)
        work["parent_bytes"] = work.get("parent_bytes",0)+record["submitted_bytes"]
        try:
            session.audit(parts,seed,declared,subject,version)
        except Diagnostic as exc:
            # A matching section may itself still contain an open proof.
            # No artifact from a rejected batch is imported.
            if exc.code!="E_PROOF":
                raise
            record["status"] = exc.actual
            work["parent_status"] = exc.actual
            return dict(work=work),session.hints if exc.actual=="open" else None
        if saved and session.reused!=[key]:
            raise ValueError("retained module missing")
        snapshot = saved or revisions.capture(session,key,selected,scope)
        record["status"] = "accepted"
        session.stage = "root"
        parts.add("root",root,remaining)
        try:
            status,combined = session.audit(parts,code,declared+remaining,subject,version)
            audit = {n:combined[n] for n in names}
        except Diagnostic as exc:
            if exc.code!="E_PROOF":
                raise
            status,audit = exc.actual,None
        if session.reused!=[key]:
            raise ValueError("shared proof module missing")
    work.update(hits=hits,shared=key,root=kernel.digest(root),
                submitted_bytes=len(root.encode()))
    return dict(work=work,comparison=(status,audit),snapshot=(domain,snapshot)),None


def crosscheck(reuse,status,axioms,code):
    compared = reuse.pop("comparison",None)
    if compared is None:
        return
    outcome,audit = compared
    if outcome!=status or (status=="accepted" and axioms!=audit):
        raise ValueError("incremental and cold proof audits disagree")
    snapshot = reuse.pop("snapshot",None)
    if snapshot and status in ("accepted","open"):
        revisions.commit(*snapshot)
    reuse.update(cold_checked=True,cold_work=dict(submitted_bytes=len(code.encode())))
    reuse["work"]["outcome"] = outcome
