"""Independent M1 proofs in fresh Lean trees. Only summaries cross the review boundary."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns

HERE = Path(__file__).resolve()
COUNT = {"S01":3,"S02":9,"S04":7,"S05":18}
SCOPE = {
    "S01":"有限生产模型的原始输入、编译实例、最优点与请求声明",
    "S02":"真实 Lean 模块的声明清单、公理依赖及传递闭包",
    "S04":"实例证明会话的依赖撤回、独立备选证明、恢复和冷重算",
    "S05":"实例核验的失败、超时、证据分歧及失败后的复用限制",
}
APPROVED = {"Classical.choice","propext","Quot.sound"}
DECLS = ["ORProof.Semantics."+k for k in
         ("coverage","bound","certify","reuseLower","runOptimal","correspondence")]+[
         "agreesNow","meaningNow","proposalNow","sameNow","originalNow","requestedNow"]


def module(text,names):
    from formal import kernel
    return kernel.check_module(kernel.ROOT,text,names)


def binding():
    from core.semantics import lower,inspect
    from formal import kernel
    from formal.semantics import generate
    raw = Path("examples/semantics/production.json").read_bytes().replace(b"\r\n",b"\n")
    host = json.loads(raw)
    if host!=dict(schema="orproof.fixed.v1",unit="CNY",quantifier="fixed_all",coverage="complete",
                  guarantee="optimal",variables=[dict(name=k,lo=0,hi=10) for k in ("x","y")],
                  scenarios=[dict(name="d10",rows=[dict(rule="demand",coefficients=[2,1],sense="ge",rhs=10)])],
                  direction="minimize",objective=[3,5],constant=0):
        raise ValueError("production source changed")
    value,x,y = min((3*i+5*j,i,j) for i in range(11) for j in range(11) if 2*i+j>=10)
    best = dict(point=[x,y],value=value)
    if kernel.lake(kernel.ROOT,"build","ORProof.Semantics").returncode:
        raise ValueError("semantic library")
    # Use the original bytes and an independent enumeration, never the generator's expected type.
    guards = f"""
def reviewSource : Task := readTask {json.dumps(raw.decode('ascii'))}
theorem reviewBinding : sourceNow = reviewSource := Eq.refl reviewSource
theorem reviewClaim : Claim reviewSource ([{x},{y}] : Point) ({value} : Int) := originalNow
theorem reviewRequest : Requested reviewSource (some ([{x},{y}], ({value} : Int))) := requestedNow
"""
    names = DECLS+["reviewBinding","reviewClaim","reviewRequest"]
    guards += "".join("run_cmd ORProof.audit "+chr(96)+n+"\n" for n in names[-3:])
    def draft(source):
        ir = lower(source)
        result = inspect(source,ir)["best"]
        text,decls,_ = generate(source,ir,result)
        if decls!=DECLS or best!=result:
            raise ValueError("wrong declaration list or solution")
        return text
    good = draft(raw)
    state,axioms,_ = module(good+guards,names)
    # A different unit leaves the optimum unchanged and passes the generator's own checks.
    replaced = draft(raw.replace(b'"CNY"',b'"USD"'))
    self_check = module(replaced,DECLS)[0]
    bad,_,log = module(replaced+guards,names)
    weakened = "\n".join("theorem requestedNow : True := by trivial" if line.startswith("theorem requestedNow ")
                         else line for line in good.splitlines())+"\n"
    wrong,_,trace = module(weakened+guards,names)
    return dict(positive=dict(status=state,solution=best,declared=sorted(axioms)),
                negative=dict(changed_unit=self_check,source_guard=bad,source_error="type mismatch" in log,
                              weak_claim=wrong,type_error="type mismatch" in trace),
                independent=dict(points=121,allowed=all(set(v)<=APPROVED for v in axioms.values())))


def dependencies():
    def audit(body,requested=("limitProof",),count=1):
        source = "import ORProof.Audit\n"+body+"\n"+("run_cmd ORProof.audit "+chr(96)+"limitProof\n")*count
        status,table,_ = module(source,list(requested))
        return [status,table.get("limitProof")]
    text = "theorem limitProof : (2:Nat) ≤ 5 := by decide +kernel"
    injected = "axiom externalBound : (2:Nat) ≤ 5\n"
    relay = "theorem bridgeBound : (2:Nat) ≤ 5 := externalBound\n"
    name = "theorem limitProof : (2:Nat) ≤ 5 := "
    return dict(positive=audit(text),negative=dict(direct=audit(injected+name+"externalBound"),
                indirect=audit(injected+relay+name+"bridgeBound"),placeholder=audit(name+"by sorry"),
                missing=audit(text,("limitProof","absentProof")),duplicate=audit(text,count=2)),
                independent=audit("theorem limitProof : True = True := propext Iff.rfl"))


def batch(b):
    from core.synthesis.branch_methods import METHOD,SPLIT
    # Two objectives share a withdrawn rule. Only the second has a separate proof.
    for name,bound,parent in (("first",3,METHOD),("second",5,METHOD),("fallback",5,SPLIT)):
        theorem = "checked"+name
        text = ("import ORProof.Audit\ntheorem "+theorem+" : (2:Nat) ≤ "+str(bound)+
                " := by decide +kernel\nrun_cmd ORProof.audit "+chr(96)+theorem+"\n")
        b.application(name,bound,dict(bound=bound),["entry/"+parent],lambda:(text,[theorem]),[])
    b.graph.resolve("lower",3,["first"])
    b.graph.resolve("upper",5,["second","fallback"])


def revocation():
    from core.math import Diagnostic
    from core.synthesis.branch_methods import RULE,catalog
    from formal.instances import Session
    s = Session()
    initial = s.check(catalog(),batch)
    try:
        s.check(catalog([RULE]),lambda b:None)
        rejection = "accepted"
    except Diagnostic as exc:
        rejection = exc.code
    empty = s.check(catalog(),batch,checks=0)
    denied = s.check(catalog([RULE]),batch,checks=0)
    restored = s.check(catalog(),batch,checks=0)
    fresh = s.check(catalog(),batch,checks=2)
    cold = Session().check(catalog(),batch,cold=True)
    return dict(positive=dict(initial=initial["status"],checked=fresh["work"]["checked"],
                              reused=fresh["work"]["reused"],restored=fresh["status"]),
                negative=dict(aborted=rejection,deferred=empty["work"]["deferred"],
                              blocked=denied["work"]["blocked"],first=denied["goals"]["lower"]["status"],
                              second=denied["goals"]["upper"]["selected"],after=restored["work"]["deferred"]),
                independent=dict(same_nodes=cold["nodes"]==fresh["nodes"]==initial["nodes"],
                                 same_goals=cold["goals"]==fresh["goals"]==initial["goals"]))


def failures():
    from unittest.mock import patch
    from formal.instances import Session
    from core.synthesis.branch_methods import catalog
    s = Session()
    success = s.check(catalog(),batch)
    for record in s._accepted.values():
        record["target_source"] += "\n-- stale"
    damaged = s.check(catalog(),batch,checks=0)
    clean = s.check(catalog(),batch,checks=0)
    problems = {}
    for label,issue in (("timeout",subprocess.TimeoutExpired("lean",1)),
                        ("io",OSError()),("forged",("accepted",{},"")),
                        ("conflict",("accepted",{"checkedfirst":[]}, "ORPROOF_AXIOMS other \n"))):
        session = Session()
        with patch("formal.instances.check_module",side_effect=[issue]*3):
            attempt = session.check(catalog(),batch,cold=True)
        later = session.check(catalog(),batch,checks=0)
        problems[label] = [attempt["status"],attempt["nodes"]["first"]["reason"],
                           attempt["goals"]["lower"]["status"],later["work"]["reused"]]
    false,_,_ = module("import ORProof.Audit\ntheorem badBound : (5:Nat) ≤ 2 := by exact Nat.le_refl 5\n"
                       "run_cmd ORProof.audit "+chr(96)+"badBound\n",["badBound"])
    return dict(positive=success["status"],negative=problems,independent=dict(real_false_bound=false,
                corrupted=damaged["nodes"]["first"]["reason"],retry=clean["work"]["reused"]))


def worker(key):
    sys.path.insert(0,str(HERE.parent/"acceptance"))
    from agent_checks import Effects
    sys.path.insert(0,str(Path.cwd()))
    from formal import kernel
    monitor = Effects(Path.cwd()/"unused")
    sys.addaudithook(monitor)
    start = monotonic_ns()
    version = kernel.build(kernel.ROOT)
    result = {"S01":binding,"S02":dependencies,"S04":revocation,"S05":failures}[key]()
    print(json.dumps(dict(result=result,effects=monitor.counts,elapsed_ns=monotonic_ns()-start,
                          toolchain=version.split(",")[0].split()[-1])))


def probe(root,key):
    child = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE),key],
                           cwd=root,capture_output=True,timeout=900)
    if child.returncode or child.stderr:
        raise ValueError("independent Lean probe failed "+key)
    return json.loads(child.stdout)


def expected(key):
    if key=="S01":
        return dict(positive=dict(status="accepted",solution=dict(point=[5,0],value=15),
                    declared=sorted(DECLS+["reviewBinding","reviewClaim","reviewRequest"])),
                    negative=dict(changed_unit="accepted",source_guard="open",source_error=True,
                                  weak_claim="open",type_error=True),
                    independent=dict(points=121,allowed=True))
    if key=="S02":
        return dict(positive=["accepted",[]],
                    negative=dict(direct=["forbidden_axiom",["externalBound"]],
                                  indirect=["forbidden_axiom",["externalBound"]],
                                  placeholder=["forbidden_axiom",["sorryAx"]],
                                  missing=["incomplete_audit",[]],duplicate=["incomplete_audit",[]]),
                    independent=["accepted",["propext"]])
    if key=="S04":
        both = ["first","second"]
        return dict(positive=dict(initial="proved",checked=both,reused=["fallback"],restored="proved"),
                    negative=dict(aborted="E_COVERAGE",deferred=both,blocked=both,first="open",
                                  second="fallback",after=both),
                    independent=dict(same_nodes=True,same_goals=True))
    if key=="S05":
        reasons = dict(timeout="backend_timeout",io="backend_error",forged="invalid_evidence",
                       conflict="invalid_evidence")
        return dict(positive="proved",negative={k:["incomplete",r,"unknown",[]] for k,r in reasons.items()},
                    independent=dict(real_false_bound="open",corrupted="invalid_evidence",retry=[]))
    raise ValueError("unregistered proof control")


def verify(data):
    from .acceptance.oracle import require
    key = data["control"]
    require(data["toolchain"]=="4.19.0" and data["version"]["toolchain"]=="leanprover/lean4:v4.19.0",
            key+" toolchain")
    require(json.dumps(data["result"],sort_keys=True)==json.dumps(expected(key),sort_keys=True),
            key+" proof mismatch")
    modules,calls = {"S01":(4,7),"S02":(7,9),"S04":(8,24),"S05":(4,28)}[key]
    counts = data["effects"]
    require(type(data["elapsed_ns"]) is int and data["elapsed_ns"]>0 and
            all(type(n) is int for n in counts.values()) and
            counts==dict(external_calls=calls,file_write_requests=5*modules,
                         other_databases=0,journal_connections=0),key+" effects")


if __name__=="__main__":
    worker(sys.argv[1])
