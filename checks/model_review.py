"""S07 and S12 probes use frozen tasks, no external prover or solver."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import process_time_ns

HERE = Path(__file__).resolve()
COUNT = {"S07":3,"S12":3}
SCOPE = {"S07":"有限整数模型的域、方向、精确标量和背包量纲与回执",
         "S12":"背包修订、库存策略提交与合成的目标、硬约束、读预算和裁判权限"}


def encode(value):
    return json.dumps(value,separators=(",",":")).encode()


def error(fn,*args,**kw):
    from core.math import Diagnostic
    try:
        fn(*args,**kw)
    except Diagnostic as e:
        return [e.code,e.path]
    return ["accepted",""]


def load(path):
    return Path("examples",path+".json").read_bytes().replace(b"\r\n",b"\n")


def numeric():
    from core.math import scalar
    from core.semantics import inspect,lower
    from frontends.task import compile_task,execute
    root = Path.cwd()
    raw = load("semantics/production")
    model = json.loads(raw)
    ir = lower(raw)
    saved = inspect(raw,ir)
    wrong = deepcopy(model)
    wrong["variables"][0]["hi"] = 9
    cases = dict(domain=error(inspect,raw,lower(encode(wrong))),
                 direction=error(inspect,raw,lower(encode(dict(model,direction="maximize")))),
                 rounded=error(lower,encode(dict(model,constant=1.0e-10))),
                 fraction=error(scalar,"Rat",0.1,"/bound"),
                 zero=error(scalar,"Rat",dict(rat=[3,0]),"/bound"),
                 boolean=error(scalar,"Nat",True,"/n"),
                 negative=error(scalar,"Nat",-1,"/n"))
    task = json.loads(load("tasks/pack"))
    old = execute(root,task,[])
    changed = deepcopy(task)
    changed["units"]["parameters"]["w"] = "kg"
    cases["unit"] = error(compile_task,root,changed)
    changed["units"]["parameters"]["capacity"] = "kg"
    new = execute(root,changed,[])
    cases["stale"] = error(execute,root,changed,[],saved=old)
    exact = scalar("Rat",dict(rat=[1,10]),"/bound")+scalar("Rat",dict(rat=[2,10]),"/bound")
    return dict(positive=dict(best=saved["best"],fraction=[exact.numerator,exact.denominator]),
                negative=cases,independent=dict(same_output=old["execution"]["output"]==new["execution"]["output"],
                rebound=[old["compiled"][k]!=new["compiled"][k] for k in ("task_ref","revision_ref")]))


def authority():
    from core.recourse import plan
    from frontends.task import execute
    root = Path.cwd()
    task = json.loads(load("tasks/pack"))
    edits = json.loads(load("tasks/pack-changes"))
    revised = execute(root,task,edits)
    denials = {}
    for key,val in (("task","0"*64),("base","0"*64),("contract",{}),("judge","self"),
                    ("guarantees",[]),("status","proved"),("budget",10000)):
        denials[key] = error(execute,root,task,[dict(edits[0],**{key:val})])
    changed = deepcopy(edits)
    changed[0]["edits"][0]["node"] = "contract"
    denials["hard_goal"] = error(execute,root,task,changed)
    raw,info,doc,prog = [load("semantics/inventory-"+k) for k in ("model","signals","commitments","selector")]
    schedule = json.loads(doc)
    selector = json.loads(prog)
    approved = plan(raw,info,doc,prog)
    recovered = plan(raw,info,doc)
    for field,val in (("max_reads",100),("judge","self"),("variables",[]),("release","approved")):
        denials["program_"+field] = error(plan,raw,info,doc,encode(dict(selector,**{field:val})))
    for tag,candidate in (("submitted",prog),("synthesized",None)):
        denials[tag] = error(plan,raw,info,encode(dict(schedule,max_reads=1)),candidate)
    selector["selectors"][0]["fallback"] = 0
    denials["violation"] = error(plan,raw,info,doc,encode(selector))
    def points(result):
        return [[e["value"] for e in row] for row in result["events"]]
    return dict(positive=dict(status=approved["status"],permission=approved["release"],
                              synthesized=recovered["status"],stages=approved["stages"],budget=approved["max_reads"]),
                negative=denials,independent=dict(points=points(approved),generated=points(recovered),
                same_commitment=approved["commitments"]==recovered["commitments"]==sha256(doc).hexdigest(),
                revision_unchanged=execute(root,task,edits)==revised,no_proof=revised["proof"] is None))


def worker(key):
    sys.path.insert(0,str(HERE.parent/"acceptance"))
    from agent_checks import Effects
    sys.path.insert(0,str(Path.cwd()))
    monitor = Effects(Path.cwd()/"unused")
    sys.addaudithook(monitor)
    start = process_time_ns()
    result = {"S07":numeric,"S12":authority}[key]()
    print(json.dumps(dict(result=result,effects=monitor.counts,cpu_ns=process_time_ns()-start)))


def probe(root,key):
    child = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE),key],
                           cwd=root,capture_output=True,timeout=90)
    if child.returncode or child.stderr:
        raise ValueError("model probe failed "+key)
    return json.loads(child.stdout)


def expected(key):
    if key=="S07":
        return dict(positive=dict(best=dict(point=[5,0],value=15),fraction=[3,10]),
                    negative=dict(domain=["E_CORRESPONDENCE","/variables"],
                                  direction=["E_CORRESPONDENCE","/direction"],rounded=["E_EXACT","/constant"],
                                  fraction=["E_TYPE","/bound"],zero=["E_ZERO","/bound/rat/1"],
                                  boolean=["E_TYPE","/n"],negative=["E_RANGE","/n"],
                                  unit=["E_UNIT","/constraints/0/2"],stale=["E_EVIDENCE","/compiled/task_ref"]),
                    independent=dict(same_output=True,rebound=[True,True]))
    if key!="S12":
        raise ValueError("unknown model review")
    # Independent demand balance: initial stock is one, then order for high
    # demand and expedite for rush, in the frozen order of public histories.
    points = [[1,i,j] for i in (0,1) for j in (0,1)]
    denials = dict(task=["E_SCOPE","/change/task"],base=["E_STALE","/change/base"],
                   hard_goal=["E_PERMISSION","/patch/edits/0/node"],
                   violation=["E_CORRESPONDENCE","/program/scenarios/0"])
    for k in ("contract","judge","guarantees","status","budget"):
        denials[k] = ["E_UNKNOWN","/change/"+k]
    for k in ("max_reads","judge","variables","release"):
        denials["program_"+k] = ["E_UNKNOWN","/program/"+k]
    for k in ("submitted","synthesized"):
        denials[k] = ["E_BUDGET","/commitments/max_reads"]
    return dict(positive=dict(status="feasible",permission="withheld",synthesized="feasible",
                              stages=[0,1,2],budget=2),negative=denials,
                independent=dict(points=points,generated=points,same_commitment=True,
                                 revision_unchanged=True,no_proof=True))


def verify(data):
    from .acceptance.oracle import require
    key = data["control"]
    require(json.dumps(data["result"],sort_keys=True)==json.dumps(expected(key),sort_keys=True),
            key+" model mismatch")
    require(type(data["cpu_ns"]) is int and data["cpu_ns"]>=0
            and set(data["effects"])=={"file_write_requests","external_calls","journal_connections","other_databases"}
            and all(type(v) is int and v==0 for v in data["effects"].values()),key+" effects")


if __name__=="__main__":
    worker(sys.argv[1])
