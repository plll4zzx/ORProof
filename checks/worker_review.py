"""Recheck the four failed worker groups on the same candidate under Linux."""
import argparse
import json
from pathlib import Path

from . import bound_review as bound, criteria_tests, frozen_cost
from .acceptance import candidate, decision, migration
from .acceptance.oracle import identity, require
from .dispatch_review import plans
from .input_review import encode
from .layer_review import same, write

PRIOR = "e4d0a54d87439a0441a6a13b84949f83e4b868fe4abc70136088b9106a3a992f"
COST = "efaeba031a51aeb4036eb2e4b601fa36e79d3bfdabf926c52e8156cc6060d7a8"
PIN = "24def3424b2c1bd56a965c55bfc06866d99d568a73bce58421764b04bd97dc57"
ITEMS = ("R34","P5-06","Q01","Q03")
LEAN = "Lean (version 4.19.0, aarch64-unknown-linux-gnu, commit 6caaee842e94, Release)"
PROBE = Path(__file__).with_name("worker_probe.py")


def allocation(root, data):
    task = json.loads((root/"examples/production/task.json").read_bytes())
    plan = json.loads((root/"examples/portfolio/study.json").read_bytes())
    budget = dict(plan["budget"],wall_ms=15000)
    tolerance = plan["quality"]["tolerance"]
    num,den = tolerance["rat"]
    scale = 1+sum(task["demand"])
    result = []
    same(sorted(data["runs"]),["repair1","repair2"],"scenarios")
    for name in sorted(data["runs"]):
        run = data["runs"][name]
        req = dict(data=task,case=name,mode="cooperative",quality=plan["quality"],
                   budget=budget,enumeration_cap=100000)
        worker,summary = run["worker"],run["summary"]
        same(run["task"],identity("allocation.trial.v1",req),"trial input")
        same(run["digest"],identity("trial.v1",[run["task"],worker]),"worker observation")
        ledger = worker["state"]["report"]["ledger"]
        same([worker["exit_code"],worker["interruption"],summary["release"]],[0,None,"withheld"],"exit")
        require(0<worker["peak_worker_bytes"]<=budget["memory_bytes"] and
                0<worker["elapsed_ns"]<=budget["wall_ms"]*10**6,"worker resources")
        for key in ("curve","lower","upper","point","providers","quality","stop"):
            same(summary[key],ledger[key],"summary "+key)
        feasible = {tuple(x):c*scale+m for (c,m),x in plans(task,name,task["locked"])}
        optimum = min(feasible.values())
        scenario = task["scenarios"][name]
        events = ledger["events"]
        order = ["greedy","prices"]+(["network"] if name=="repair2" else [])
        same([e["source"] for e in events],order,"provider order")
        same(len(ledger["curve"]),len(order),"curve length")
        prev = 0
        lower = None
        for i,(step,event) in enumerate(zip(ledger["curve"],events)):
            require(prev<=event["arrived_ns"]<=event["finished_ns"]<=worker["elapsed_ns"],"event clock")
            prev = event["finished_ns"]
            same([event["status"],event["scope"],step["source"],step["at_ns"]],
                 ["verified",ledger["scope"],order[i],prev],"verified event")
            if i==0:
                point = tuple(event["payload"]["x"])
                require(point in feasible,"greedy feasibility")
                upper = feasible[point]
                quality = dict(reached=False,reason="missing_bound")
            else:
                if i==1:
                    # Cheapest capacity ignoring eligibility, plus unavoidable baseline moves.
                    slots = sorted(p for p,c in zip(scenario["price"],scenario["capacity"]) for _ in range(c))
                    displaced = sum(max(0,sum(col)-c) for col,c in zip(zip(*task["baseline"]),scenario["capacity"]))
                    same(event["payload"]["price"],slots[scale-2],"marginal price")
                    lower = sum(slots[:scale-1])*scale+displaced
                else:
                    lower = upper = optimum
                require(lower<=optimum<=upper,"original optimum")
                left,right = (upper-lower)*den,lower*num
                same(left<=right,i==len(order)-1,"first admissible stop")
                quality = dict(base=lower,gap=upper-lower,left=left,right=right,
                               reached=left<=right,reason="cross_product")
            same(step["quality"],dict(quality,reference="optimum",tolerance=tolerance),"tolerance")
            providers = dict(lower=[None,"prices","network"][i],upper="network" if i==2 else "greedy")
            same([step["lower"],step["upper"],step["providers"]],[lower,upper,providers],"curve bounds")
        same([ledger["lower"],ledger["upper"],ledger["quality"],ledger["providers"]],
             [lower,upper,step["quality"],providers],"final bounds")
        same(feasible.get(tuple(ledger["point"]["x"])),upper,"returned allocation")
        same([summary["upper_pair"],summary["lower_pair"]],[list(divmod(v,scale)) for v in (upper,lower)],"units")
        result.append([len(feasible),optimum,lower,upper,summary["stop"],summary["pending"]])
    return result


def repair(root, data):
    paused,after,cold = (data[k] for k in ("paused","after","cold"))
    scope = {k:paused[k] for k in ("task","program","revision","index","mode","limits")}
    scope["workspace"] = data["workspace"]
    same(paused["ticket"],dict(scope,schema="orproof.resume.v1",id=identity("resume.v1",scope)),"resume identity")
    for k in ("program","revision","task","mode"):
        same(after[k],paused[k],"resume "+k)
    same([data["indices"],paused["index"],after["resumed_from"],after["index"],after["ticket"]],
         [[0,1,2],1,1,2,None],"no duplicate check")
    same([paused["limits"]["paths"],paused["limits"]["modules"],paused["proof"]["status"],
          paused["proof"]["reason"],paused["cases"][0]["frontier"]],[1,0,"unknown","budget",[[2]]],"budget")
    require(any(p==dict(kind="proof",reason="budget") for p in paused["pending"]),"lost proof obligation")
    for row,limits in ((paused,paused["limits"]),(after,after["limits"]),(cold,after["limits"])):
        costs = row["resources"]
        require(0<costs["worker_ns"]<=costs["elapsed_ns"] and costs["worker_ns"]<=limits["wall_ms"]*10**6
                and 0<costs["peak_worker_bytes"]<=limits["memory_bytes"] and
                costs["kernel_calls"]==row["proof"]["calls"]<=limits["modules"] and
                costs["paths"]==sum(c["paths"] for c in row["cases"])<=limits["paths"],"resource totals")
    for key in ("cases","proof","status","pending"):
        same(after[key],cold[key],"cold "+key)
    same([data["differences"],after["pending"],after["cases"][0]["status"]],[[],[],"instance_checked"],"completion")
    proof,trust = after["proof"],after["trust"]
    receipt = proof["receipt"]
    deps,abstract,backend = proof["dependencies"],receipt["abstract"],receipt["backend"]
    files = ["../core/"+p for p in ("analysis/flow.py","contracts/spec.py","math/terms.py",
                                     "problem/__init__.py","program/lower.py")]
    files.extend(["ORProof/Audit.lean","ORProof/Loop.lean","kernel.py","lake-manifest.json",
                  "lakefile.toml","lean-toolchain","loops.py","receipts.py"])
    same(deps["sources"],{f:decision.digest((root/"formal"/f).read_text(encoding="utf8").encode())
                          for f in files},"frozen proof sources")
    for row,kind,skip in ((abstract,"abstract-goal.v1",("id",)),(backend,"lean-theorem.v1",("id","status","axioms"))):
        same(row["id"],identity(kind,{k:v for k,v in row.items() if k not in skip}),kind)
    same([backend["goal"],backend["bundle_ref"],backend["target_sha256"],backend["environment"],backend["audit"]],
         [abstract["id"],proof["graph"],deps["target"],LEAN,deps["sources"]["ORProof/Audit.lean"]],"backend")
    same([proof["program"],abstract["program"],trust["dependencies"]["program"]],[after["program"]]*3,"program")
    same([trust["problem"],trust["dependencies"]["workspace"],trust["interpreter"],deps["task"]["task"]],
         [abstract["problem"],data["workspace"],deps["semantic"],after["task"]],"dependencies")
    same([trust["rule"],receipt["rule"],deps["rule"]],["orproof.total-loop.v2"]*3,"rule")
    same([trust["assumptions"],trust["backend"],trust["translation"],trust["toolchain"],trust["kernel_calls"]],
         [[],"lean","trusted",LEAN,1],"trust")
    same([receipt["translations"][k] for k in ("source_to_core","core_to_lean","python_to_lean")],
         ["trusted","trusted","open"],"translations")
    same(trust["axioms"],backend["axioms"],"reported axioms")
    same(sorted(backend["axioms"]),sorted(row[0] for row in deps["claims"]),"audit coverage")
    require("checkedLoop" in backend["axioms"] and all(set(a)<={"propext","Quot.sound","Classical.choice"}
            for a in backend["axioms"].values()),"unapproved axioms")
    return [len(files),len(backend["axioms"]),cold["resources"]["kernel_calls"]]


def assess(data, report):
    same(report["review_sha256"],PRIOR,"previous review")
    same(data["version"],report["binding"]["version"],"candidate version")
    same(data["sources"],{"criteria_tests.py":criteria_tests.checker(),
                          PROBE.name:decision.digest(PROBE.read_bytes().replace(b"\r\n",b"\n"))},"collectors")
    same(data["lean"],LEAN,"toolchain")
    registry = {**report["criteria"]["requirements"],**report["criteria"]["packages"]}
    tests = dict(data["registered"],schema="orproof.criteria-tests.v1",checker=data["sources"]["criteria_tests.py"],
                 acceptance="open",commit=report["binding"]["commit"])
    criteria_tests.verify(tests,report["binding"],registry,ITEMS)
    with candidate.checkout(migration.CLIENT_FIX) as root:
        return check_workers(root,data)


def check_workers(root, data):
    """Reconstruct observations after checking the registry for this specific checkout."""
    result = data["registered"]["result"]
    same([result["ran"],result["runtime"]["system"],result["runtime"]["machine"]],[21,"Linux","aarch64"],"platform")
    a,r = data["allocation"],data["repair"]
    bounds = allocation(root,a)
    audited = repair(root,r)
    paused,after = r["paused"],r["after"]
    rows = {
        "R34": ("核对两个协同来源、质量停止和流量证据重放，按原约束枚举两组分配",
                (["quality",["network"]],bounds[0][-2:]),
                (["E_REPLAY","E_SCOPE"],a["denied"]),
                ([64,57,57,58],bounds[0][:4])),
        "P5-06": ("复算停止判据和两级目标，重放超时、单进程内存预检与取消",
                  (["optimal",[]],bounds[1][-2:]),
                  ([[k,None,"withheld",True] for k in ("timeout","memory_limit","cancelled")],a["stops"]),
                  ([15,100,100,100],bounds[1][:4])),
        "Q01": ("对照规则、假设、源码和 Lean 回执，核对冷重放并保留翻译与实现边界",
                (["proved","proved","equal","open"],[after["status"],after["proof"]["receipt"]["backend"]["status"],
                                                      after["trust"]["cold_audit"],after["trust"]["implementation_refinement"]]),
                (["unknown","inconclusive","passed"],[paused["proof"]["status"],paused["trust"]["cold_audit"],
                            result["tests"]["tests.test_refinement.Refinement.test_timeout_and_forged_receipt"]]),
                ([13,7,1],audited)),
        "Q03": ("核对路径和证明预算、未检查分支及恢复记录，拒绝改限、错绑与重复续跑",
                (["incomplete",1,0],[paused["status"],paused["resources"]["paths"],paused["resources"]["kernel_calls"]]),
                (["E_EVIDENCE","E_SCOPE","E_STALE"],r["denied"]),
                ([1,2,2],[after["resumed_from"],after["resources"]["paths"],r["cold"]["resources"]["paths"]]))
    }
    for key,(_,positive,negative,independent) in rows.items():
        for expected,actual in (positive,negative,independent):
            same(actual,expected,key)
    return rows


def replay(root, path, pin):
    report = frozen_cost.replay_terms(root)
    cost = root/"cost.observations.json"
    with cost.open("xb") as out:
        out.write((bound.BASE/"close-08/cost.json").read_bytes().replace(b"\r\n",b"\n"))
    report = frozen_cost.extend(root,report,cost,COST)
    sheet = decision._read(root/"full-cost.json",PRIOR)
    target = root/"workers.json"
    with target.open("xb") as out:
        out.write(path.read_bytes().replace(b"\r\n",b"\n"))
    data = decision._read(target,pin)
    for key,(reason,*pairs) in assess(data,report).items():
        prior = sheet["items"][key]
        rule = report["items"][key]
        same([prior["status"],rule["status"]],["FAILED","FAILED"],key+" original failure")
        tests = data["registered"]
        group = tests["groups"][key]
        checks = dict(zip(("positive","negative","independent"),pairs))
        checks["registered"] = (dict.fromkeys(group,"passed"),{t:tests["result"]["tests"][t] for t in group})
        scope = (report["criteria"]["packages"][key]["criterion"].split("|")[-2].strip() if key=="P5-06" else
                 report["criteria"]["requirements"][key]["source"]["requirement"][1])
        row = dict(status="PASSED",reviewer="checks.worker_review",reason=reason,scope=scope,
                   trust="限冻结版 Linux 单进程实例和登记反例，信任宿主、Python、工具链和时钟。"
                         "保留 macOS 失败，不含并行、整树内存或实现精化。",
                   artifacts=prior["artifacts"]+[dict(file=target.name,sha256=pin)],
                   observations={k:dict(command="python3 -I -B -X utf8 ../worker_probe.py "+migration.PINS[migration.CLIENT_FIX],
                                        input=key+"/"+k+" "+migration.CLIENT_FIX,
                                        expected=encode(a),actual=encode(b),artifact=pin) for k,(a,b) in checks.items()})
        decision._check_item(root.resolve(),key,rule,row)
        sheet["items"][key] = row
    digest = write(root/"full-workers.json",sheet)
    result = bound.inspect(root,"workers",digest)
    same(result["binding"],report["binding"],"candidate identity")
    for key,row in report["items"].items():
        same(result["items"][key]["status"],"PASSED" if key in ITEMS else row["status"],key)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory",type=Path,required=True)
    parser.add_argument("--review",nargs=2,metavar=("FILE","SHA256"))
    args = parser.parse_args()
    path,pin = args.review or (bound.BASE/"close-09/workers.json",PIN)
    result = replay(args.directory,Path(path),pin)
    print(result["status"],result["counts"],result["review_sha256"],write(args.directory/"verdict.json",result))
    return int(result["status"]!="PASSED")


if __name__=="__main__":
    raise SystemExit(main())
