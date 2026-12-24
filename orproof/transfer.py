"""Generate Lean obligations from concrete integer requests and typed recovery terms."""
from formal import expected, kernel
from .integer import CAPTURE
from .language import render


def dot(a,x):
    return "("+" + ".join(f"({c} : Int) * ({v})" for c,v in zip(a,x,strict=True))+")"


def feasible(model,x):
    signs = {"ge":"≥","le":"≤","eq":"="}
    rows = [f"({dot(a,x)} {signs[op]} ({b} : Int))" for op,*a,b in model["rows"]]
    return " ∧ ".join(rows) or "True"


def terms(entry):
    model = entry["request"]["model"]
    xs = [f"z{i}" for i in range(len(model["variables"]))]
    return model,xs,"∀ "+" ".join(xs)+" : Int, "+feasible(model,xs)+" → "


def goal(entry):
    m,xs,binder = terms(entry)
    reply = entry["reply"]
    c = reply["certificate"]
    if reply["status"]=="infeasible":
        return binder+"False"
    p = c["point"]
    a = m["objective"]
    op = "≤" if m["direction"]=="minimize" else "≥"
    if reply["status"]=="unbounded":
        y = [f"({v} : Int) + t * ({d})" for v,d in zip(p,c["ray"],strict=True)]
        sign = "-" if op=="≤" else "+"
        return f"∀ t : Int, 0 ≤ t → ({feasible(m,y)}) ∧ {dot(a,y)} {op} {dot(a,p)} {sign} t"
    v = c["value"]
    return f"({feasible(m,p)}) ∧ {dot(a,p)} = ({v} : Int) ∧ ({binder}({v} : Int) {op} {dot(a,xs)})"


def proof(entry):
    if entry["reply"]["status"]=="optimal":
        return "by\n  refine ⟨by decide +kernel, by decide +kernel, ?_⟩\n  intros\n  omega"
    return "by\n  intros\n  omega"


def audit(entry,out,i):
    host = expected.Expectations()
    stmt = goal(entry)
    host.theorem("certificate",stmt)
    module,names = host.attach(f"import ORProof.Semantics\ntheorem certificate : {stmt} := {proof(entry)}\nrun_cmd ORProof.audit `certificate",["certificate"])
    (out/f"Child{i}.lean").write_text(module,encoding="utf8")
    status,axioms,log = kernel.audited_module(kernel.ROOT,module,names)
    (out/f"Child{i}.log").write_text(log,encoding="utf8")
    entry.update(audit=status,module=kernel.digest(module),axioms=axioms)
    if status!="accepted":
        raise ValueError("child certificate "+status)


def obligations(profile,program,ir,parent,theorem,cases,indent):
    history = []
    for i,entry in enumerate(profile.transcript):
        history.extend(entry["parameters"]+entry["reply"]["certificate"]["point"])
        theorem(f"child{i}",goal(entry),proof(entry))
    idx = next(i for i,p in enumerate(program.procedures) if p.name==CAPTURE)
    theorem("bindings",f"∀ r, Certified beforeSource r → "
            f"(r.events.filterMap fun e => if e.proc == {idx} then e.result else none) = {history}",
            "by\n  intro r h\n  rw [StackMachine.unique h beforeRun]\n  decide +kernel")
    m,xs,binder = terms(entry)
    point = entry["reply"]["certificate"]["point"]
    sign = 1 if parent["direction"]==m["direction"] else -1
    def converted(values):
        return f"({sign} : Int) * {dot(m['objective'],values)} + ({m['offset']} : Int)"
    mapping = "["+", ".join(profile.recovery[k] for k in ir.order)+"]"
    actual = " ".join(f"({v} : Int)" for v in point)
    fn = "(fun "+" ".join(xs)+" : Int => "+mapping+")"
    theorem("recoveryPoint",f"{fn} {actual} = recovered","by decide +kernel")
    theorem("recoveryDomain",binder+f"inside target.variables {mapping} ∧ safe target {mapping} = true",
            "by\n  intros\n  simp [target, inside, safe, accepts, dot] <;> omega")
    theorem("recoveryCost",binder+f"cost target {mapping} = {converted(xs)}",
            "by\n  intros\n  simp [target, cost, dot] <;> omega")
    names = {k:f"x{j}" for j,k in enumerate(ir.order)}
    projected = [render(t,names) for t in profile.project]
    original = "["+", ".join(names.values())+"]"
    domain = f"inside target.variables {original} ∧ safe target {original} = true"
    theorem("projection","∀ "+" ".join(names.values())+" : Int, "+domain+" → "
            f"({feasible(m,projected)}) ∧ better target ({converted(projected)}) (cost target {original}) = true",
            "by\n  intros\n  simp [target, inside, safe, accepts, dot, cost, better] at * <;> omega")
    args = " ".join(names.values())
    witness = " ".join(f"({arg})" for arg in projected)
    theorem("transferBound",f"∀ y, inside target.variables y ∧ safe target y = true → "
            f"better target ({converted(point)}) (cost target y) = true",
            f"""by
  intro tail h
{cases}
{indent}  cases tail with
{indent}  | cons _ _ => simp [target,inside] at h
{indent}  | nil =>
{indent}    have proj := projection {args} h
{indent}    have bound := child{i}.2.2 {witness} proj.1
{indent}    have link := proj.2
{indent}    simp [target, better, cost, dot] at link ⊢
{indent}    <;> omega""")
    return i,actual
