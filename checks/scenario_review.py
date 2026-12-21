"""Independent finite checks of B14 rule inventories and information timing."""
from copy import deepcopy
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from time import process_time_ns

PINS = {"AB":"606f3a0ba0783aae9452cd2f2313323d3366a68000f53e09687455a5e21c1063",
        "BC":"3f44c16f725581d123d82caa340a5f522a5210b49e4c5b81d4b777c011239233"}
RULES = ["capacity_first","capacity_second","deadline_0_1","lock_0_0"]
SCOPE = {"S06":"B14 两个共同排程模型的十六处硬规则与编译后约束",
         "S08":"B14 单次决策，两个情景、两轮信号和三个决策时点"}
COUNT = {"S06":4,"S08":15}


def encode(obj):
    return json.dumps(obj,separators=(",",":")).encode()


def contract(label,stage,hidden=False):
    return dict(schema="orproof.information.v1",source_sha256=PINS[label],decision_stage=stage,
                scenarios=[dict(name=k,rules=RULES,history=["normal","normal" if hidden else k]) for k in label])


def feasible(name):
    # The original planning rules use total production and a first-period deadline.
    lo,hi = {"A":(3,3),"B":(2,2),"C":(2,3)}[name]
    return [p for p in product(range(3),repeat=3) if p[0]>=2 and lo<=sum(p)<=hi]


def pairs(label,visible):
    return [(a,b) for a,b in product(*map(feasible,label)) if visible or a==b]


def failure(fn,*args):
    from core.math import Diagnostic
    try:
        fn(*args)
        return "accepted"
    except Diagnostic as exc:
        return exc.code+exc.path


def inventory(label,raw):
    from core.information import analyze
    from core.semantics import inspect,lower,reify
    ir = lower(raw)
    model = json.loads(raw)
    info = contract(label,0)
    view = reify(ir)
    result = inspect(raw,ir)
    omitted = []
    for i,j in product(range(2),range(4)):
        changed = deepcopy(model)
        del changed["scenarios"][i]["rows"][j]
        src = encode(changed)
        altered = lower(src)
        # Source and IR agree even after deleting a redundant rule. The separately
        # held inventory must still reject it, with or without a refreshed input hash.
        inspect(src,altered)
        rebound = dict(info,source_sha256=sha256(src).hexdigest())
        omitted.append([failure(analyze,src,encode(info)),failure(analyze,src,encode(rebound))])
    return dict(positive=result["points"],independent=dict(common=result["feasible"],
                individual=result["by_scenario"],rules=[[r["rule"] for r in s["rows"]] for s in view["scenarios"]]),
                negative=omitted)


def timing(label,raw):
    from core.information import analyze
    target = json.loads(raw)
    changed = encode(dict(target,quantifier="per_scenario"))
    outcomes = []
    for hidden,stage in product((False,True),range(3)):
        info = encode(contract(label,stage,hidden))
        r = analyze(raw,info)
        accepted = []
        refused = []
        for a,b in pairs(label,True):
            action = encode([dict(scenario=k,point=p) for k,p in zip(label,(a,b))])
            code = failure(analyze,raw,info,action)
            if code=="accepted":
                accepted.append([list(a),list(b)])
            else:
                refused.append(code)
        outcomes.append(dict(stage=stage,hidden=hidden,earliest=r["earliest"],feasible=r["feasible"],
                             release=r["release"],accepted=accepted,refused=refused))
    doc = contract(label,0)
    return dict(positive=outcomes,independent=len(outcomes[0]["accepted"]),
                negative=[failure(analyze,changed,encode(dict(doc,source_sha256=sha256(changed).hexdigest()))),
                          failure(analyze,raw,encode(dict(doc,scenarios=doc["scenarios"][:1])))])


def expected(key,label):
    common = len(pairs(label,False))
    if key=="S06":
        return dict(positive=27,independent=dict(common=common,individual={n:len(feasible(n)) for n in label},
                    rules=[RULES,RULES]),negative=[["E_CORRESPONDENCE/information/source_sha256",
                    f"E_CORRESPONDENCE/information/scenarios/{i}/rules"] for i in range(2) for _ in range(4)])
    outcomes = []
    for hidden,stage in product((False,True),range(3)):
        earliest = 0 if common else None if hidden else 2
        allowed = pairs(label,not hidden and stage==2)
        outcomes.append(dict(stage=stage,hidden=hidden,earliest=earliest,feasible=bool(allowed),
                             release="withheld",accepted=[[list(a),list(b)] for a,b in allowed],
                             refused=["E_FUTURE/policy/1/point"]*(len(pairs(label,True))-len(allowed))))
    return dict(positive=outcomes,independent=common,
                negative=["E_CORRESPONDENCE/quantifier","E_CORRESPONDENCE/information/scenarios"])


def worker(key):
    sys.path.insert(0,str(Path(__file__).resolve().parent/"acceptance"))
    from agent_checks import Effects
    sys.path.insert(0,str(Path.cwd()))
    inputs = {k:Path(f"examples/tasks/periods-{k.lower()}-model.json").read_bytes().replace(b"\r\n",b"\n")
              for k in PINS}
    monitor = Effects(Path.cwd()/"unused")
    sys.addaudithook(monitor)
    start = process_time_ns()
    check = {"S06":inventory,"S08":timing}[key]
    rows = {k:check(k,v) for k,v in inputs.items()}
    print(json.dumps(dict(rows=rows,cpu_ns=process_time_ns()-start,effects=monitor.counts,
                          sources={k:sha256(v).hexdigest() for k,v in inputs.items()})))


def probe(root,key):
    proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(Path(__file__).resolve()),key],
                          cwd=root,capture_output=True,timeout=90)
    if proc.returncode or proc.stderr:
        raise ValueError("scenario probe failed "+key)
    return json.loads(proc.stdout)


def verify(data):
    from .acceptance.oracle import require
    key = data["control"]
    desired = {k:expected(key,k) for k in PINS}
    require(data["sources"]==PINS and json.dumps(data["rows"],sort_keys=True)==json.dumps(desired,sort_keys=True),
            key+" scenario mismatch")
    require(type(data["cpu_ns"]) is int and data["cpu_ns"]>=0
            and set(data["effects"])=={"file_write_requests","external_calls","journal_connections","other_databases"}
            and all(type(v) is int and v==0 for v in data["effects"].values()),key+" effects")


if __name__=="__main__":
    worker(sys.argv[1])
