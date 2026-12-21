"""Review instance scope, finite transport and executable identity on the six M1 tasks."""
import argparse
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from time import process_time_ns

HERE = Path(__file__).resolve()
COMMAND = "python -B -X utf8 -m checks.transfer_review"
SCOPES = {"S03":"六份 M1 任务的执行、实例保证与算法族结论",
          "S09":"背包双向列置换、B14 投影和整数规划松弛的恢复权限",
          "S10":"调度程序的决策、执行制品、行动与观测轨迹"}
TASKS = ("schedule","pack","schedule-longest","pack-swapped","periods-ab","periods-bc")


def reject(fn,*args,**options):
    from core.math import Diagnostic
    try:
        fn(*args,**options)
    except Diagnostic as exc:
        return exc.code
    return "accepted"


def read(name):
    return json.loads(Path("examples/tasks",name+".json").read_bytes())


def scopes(rows):
    from frontends.task import execute
    observed,negative = {},{}
    for name in TASKS:
        row = rows[name]
        spec = read(name)
        run = execute(Path.cwd(),spec,row["changes"])
        proof = row["proof"]
        trust = run["compiled"]["trust_manifest"]
        obs = run["execution"]
        observed[name] = [proof["scope"],proof["status"],proof["family"],obs["scope"],obs["family"],
                          obs["cost"]["complexity"],trust["program_theorem"],trust["publication"],
                          obs==row["execution"]]
        bad = deepcopy(run)
        bad["execution"]["family"] = "proved"
        negative[name] = reject(execute,Path.cwd(),spec,row["changes"],saved=bad)
    business = [rows[n]["proof"]["business_optimality"] for n in TASKS[-2:]]
    return dict(positive=observed,negative=negative,independent=business)


def transfer(rows):
    from core.transforms.permutation import check
    from frontends.task import compile_task
    source,target = [compile_task(Path.cwd(),read(n)) for n in ("pack","pack-swapped")]
    mapping = read("columns")
    x = dict(x=[1,1,0,1,0])
    result = check(source,target,mapping,x)
    reverse = check(target,source,dict(mapping,order=result["inverse"]),result["point"])
    def value(bits,weights,values):
        weight = sum(a*b for a,b in zip(bits,weights))
        return weight<=10,sum(a*b for a,b in zip(bits,values))
    original = ([2,3,4,5,9],[3,4,5,8,10])
    swapped = ([9,3,4,5,2],[10,4,5,8,3])
    def swap(p):
        return [p[4],p[1],p[2],p[3],p[0]]
    points = list(product((0,1),repeat=5))
    comparison = [value(p,*original)==value(swap(p),*swapped) and swap(swap(p))==list(p)
                  for p in points]
    optimum = max(v for valid,v in (value(p,*original) for p in points) if valid)
    denials = dict(identity=reject(check,source,target,dict(mapping,order=list(range(5))),x),
                   duplicate=reject(check,source,target,dict(mapping,order=[0,1,2,3,0]),x),
                   not_optimal=reject(check,source,target,mapping,dict(x=[0]*5)),
                   wrong_way=reject(check,target,source,mapping,x))
    return dict(positive=dict(matches=result==rows["transfer"],point=result["point"],recovered=reverse["point"],
                              original_reusable=result["unchanged_feasible"],scope=result["scope"]),
                negative=denials,independent=dict(equal=sum(comparison),total=len(points),optimum=optimum,
                unmapped=value(x["x"],*swapped)[0],mapped=value(swap(x["x"]),*swapped)[0]))


def execution(rows):
    from frontends.task import execute
    task = read("schedule")
    changes = rows["schedule"]["changes"]
    clean = execute(Path.cwd(),task,changes)
    actions = clean["execution"]["actions"]
    alternative = [1-i for i in actions]
    jobs = read("three")["p"]
    def makespan(assignment):
        return max(sum(p for p,m in zip(jobs,assignment) if m==k) for k in (0,1))
    cases = {}
    for key,edit in (
            ("decision",lambda e:e["output"]["point"].update(m=alternative)),
            ("actions",lambda e:e.update(actions=alternative)),
            ("artifact",lambda e:e["implementation"].update(id="0"*64)),
            ("runtime",lambda e:e["implementation"].update(runtime="other")),
            ("program",lambda e:e.update(program="0"*64)),
            ("trace",lambda e:e["trace"].pop()),
            ("complexity",lambda e:e["cost"].update(complexity="proved"))):
        bad = deepcopy(clean)
        edit(bad["execution"])
        cases[key] = reject(execute,Path.cwd(),task,changes,saved=bad)
    return dict(positive=dict(replayed=clean==execute(Path.cwd(),task,changes,saved=clean),
                              recorded=clean["execution"]==rows["schedule"]["execution"]),
                negative=cases,independent=dict(actions=actions,other=alternative,
                original_cost=makespan(actions),other_cost=makespan(alternative)))


def worker():
    sys.path.insert(0,str(HERE.parent/"acceptance"))
    from agent_checks import Effects
    sys.path.insert(0,str(Path.cwd()))
    rows = json.load(sys.stdin)
    monitor = Effects(Path.cwd()/"unused")
    sys.addaudithook(monitor)
    results = {}
    for key,check in (("S03",scopes),("S09",transfer),("S10",execution)):
        before = monitor.counts.copy()
        start = process_time_ns()
        result = check(rows)
        results[key] = dict(result=result,cpu_ns=process_time_ns()-start,
                            effects={k:v-before[k] for k,v in monitor.counts.items()})
    print(json.dumps(results))


def probe(root,rows):
    child = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE)],cwd=root,
                           input=json.dumps(rows).encode(),capture_output=True,timeout=180)
    if child.returncode or child.stderr:
        raise ValueError("transfer review failed")
    return json.loads(child.stdout)


def expected(key):
    if key=="S03":
        observations = {n:["original_common_feasibility" if n.startswith("periods-") else "instance_decision",
                           "refuted" if n=="schedule-longest" else "proved","open","single_execution",
                           "open","open","open","withheld",True] for n in TASKS}
        return dict(positive=observations,negative=dict.fromkeys(TASKS,"E_EVIDENCE"),independent=["open","open"])
    if key=="S09":
        return dict(positive=dict(matches=True,point=dict(x=[0,1,0,1,1]),recovered=dict(x=[1,1,0,1,0]),
                                  original_reusable=False,scope="finite_instance_optimum"),
                    negative=dict(identity="E_MAP",duplicate="E_MAP",not_optimal="E_EVIDENCE",wrong_way="E_EVIDENCE"),
                    independent=dict(equal=32,total=32,optimum=15,unmapped=False,mapped=True))
    if key!="S10":
        raise ValueError("unknown transfer review")
    return dict(positive=dict(replayed=True,recorded=True),
                negative=dict.fromkeys(("decision","actions","artifact","runtime","program","trace","complexity"),
                                       "E_EVIDENCE"),
                independent=dict(actions=[1,0,1],other=[0,1,0],original_cost=2,other_cost=2))


def checker():
    from .acceptance import candidate
    from . import additional_tests
    pins = [candidate.checker_digest(),additional_tests.checker(),sha256(HERE.read_bytes().replace(b"\r\n",b"\n")).hexdigest()]
    return sha256("".join(pins).encode()).hexdigest()


def verify(data,binding):
    from .acceptance import migration,rebinding,decision
    from .acceptance.oracle import require
    from . import additional_tests
    require(data["schema"]=="orproof.transfer-review.v1" and data["command"]==COMMAND and
            data["commit"]==binding["commit"]==migration.CLIENT_FIX and data["version"]==binding["version"]
            and data["receipt"]==binding["receipt"] and data["task_runs"]==binding["task_runs"]==rebinding.CLIENT_RUNS
            and data["acceptance"]=="open" and data["checker"]==checker() and data["scope"]==SCOPES and
            datetime.fromisoformat(data["timestamp"]).tzinfo is not None,"early review binding")
    raw = (json.dumps(data["additional"],sort_keys=True,indent=2)+"\n").encode()
    require(decision.digest(raw)==data["test_digest"],"early test digest")
    additional_tests.verify(data["additional"],binding["version"])
    require(set(data["observations"])==set(SCOPES) and data["enumerated"]==2080,"early scope")
    for key,row in data["observations"].items():
        require(json.dumps(row["result"],sort_keys=True)==json.dumps(expected(key),sort_keys=True),
                key+" mismatch")
        require(type(row["cpu_ns"]) is int and row["cpu_ns"]>=0 and
                set(row["effects"])=={"file_write_requests","external_calls","other_databases","journal_connections"}
                and all(type(n) is int and n==0 for n in row["effects"].values()),key+" effects")


def main():
    from .acceptance import candidate,decision,migration,oracle,rebinding,replay
    from . import additional_tests
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite",nargs=2,required=True,metavar=("DIR","COMBINE_DIGEST"))
    parser.add_argument("--tasks",nargs=2,required=True,metavar=("ARCHIVE_OR_DIR","TASK_DIGEST"))
    parser.add_argument("--additional",nargs=2,required=True,metavar=("RESULT","SHA256"))
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    commit = migration.CLIENT_FIX
    supplement = decision._read(Path(args.additional[0]),args.additional[1])
    rows,pin = replay.transcript(Path(args.tasks[0]),commit)
    oracle.require(pin==args.tasks[1]==rebinding.CLIENT_RUNS,"early task pin")
    with candidate.checkout(commit) as root:
        source = candidate.inspect_candidate(root,client_repair=args.suite)
        additional_tests.verify(supplement,source["version"])
        tasks = rebinding.verify_fresh(root,commit,oracle.read_bundle(),rows,pin)
        row = dict(schema="orproof.transfer-review.v1",commit=commit,version=source["version"],
                   receipt=source["receipt"],command=COMMAND,task_runs=pin,checker=checker(),scope=SCOPES,
                   timestamp=datetime.now(timezone.utc).isoformat(),acceptance="open",
                   additional=supplement,test_digest=args.additional[1],enumerated=sum(t["points"] for t in tasks.values()),
                   observations=probe(root,rows))
    verify(row,decision.binding(dict(source,task_runs=pin)))
    raw = (json.dumps(row,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()
    with args.output.open("xb") as f:
        f.write(raw)
    print(json.dumps(dict(sha256=sha256(raw).hexdigest(),passed=sorted(SCOPES),acceptance="open")))


if __name__=="__main__":
    main() if __package__ else worker()
