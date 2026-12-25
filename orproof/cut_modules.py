"""Reuse only regenerated parent cuts. Lean rechecks each use at its full type."""
from pathlib import Path
from tempfile import TemporaryDirectory

from core.math import Diagnostic, identity
from core.program import lower
from formal import kernel
from formal.family_parts import Session
from .modules import bindings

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


def incremental(comp,old,task,code,names,version):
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
    work = dict(hits=[],sections=common,changed=sorted(set(comp.slices)-set(common)))
    if not common:
        return dict(work=work)
    if not code.startswith(parent.header):
        raise ValueError("incompatible module header")
    root = code[len(parent.header):]
    seed = parent.header
    declared,hits = [],[]
    for i in common:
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
    return compare("composition.v1",task.id,version,code,seed,declared,
                   OPTIONS+root,names,names,hits,work)


def compare(binding,subject,version,code,seed,declared,root,remaining,names,hits,work):
    parts = Parts()
    key = parts.add("shared",seed,declared)
    root = "import Part"+key+"\n"+root
    with TemporaryDirectory() as directory:
        session = Session(Path(directory),binding)
        try:
            session.audit(parts,seed,declared,subject,version)
        except Diagnostic as exc:
            # A matching section may itself still contain an open proof.
            # No artifact from a rejected batch is imported.
            if exc.code!="E_PROOF":
                raise
            work.update(parent_status=exc.actual,parent_bytes=len(seed.encode()))
            return dict(work=work)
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
                submitted_bytes=len(root.encode()),parent_bytes=len(seed.encode()))
    return dict(work=work,comparison=(status,audit))


def crosscheck(reuse,status,axioms,code):
    compared = reuse.pop("comparison",None)
    if compared is None:
        return
    outcome,audit = compared
    if outcome!=status or (status=="accepted" and axioms!=audit):
        raise ValueError("incremental and cold proof audits disagree")
    reuse.update(cold_checked=True,cold_work=dict(submitted_bytes=len(code.encode())))
    reuse["work"]["outcome"] = outcome
