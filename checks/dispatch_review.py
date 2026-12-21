"""Independent finite audit of B14 host events on the frozen M1 candidate."""
from itertools import product
from pathlib import Path
import sys

from . import criteria_review
from .acceptance.oracle import identity, require
from .layer_review import same

ITEMS = ("R36", "R37", "Q07", "R35")
PROBE = Path(__file__).with_name("dispatch_observations.py")
REVIEWER = "checks.dispatch_review"
TRUST = ("限 B14 合成日志，依赖主机时钟、角色、存储与 Lean 核验环境。独立枚举核对原问题，"
         "不授予真实发布、采购权限，不推断最小冲突。")
TASK = "6719bf6c6388679bc0ef43fd35470964cb134b784c072db4efd733256cd1e053"
STREAM = "a9b0ab1b5fc0567994d3e4a8ce8b15aebc6458e59100a475e3bb43320a7f07cb"


def plans(task, case, locks):
    """All integer splits, scored from order and bucket data, without flow reduction."""
    scenario = task["scenarios"][case]
    options = []
    for due, n, minimum in zip(task["deadlines"],task["demand"],locks):
        options.append([row for row in product(range(n+1),repeat=len(minimum))
                        if sum(row)==n and all(x>=m and (not x or shift<=due)
                                              for x,m,shift in zip(row,minimum,task["shifts"]))])
    for matrix in product(*options):
        totals = list(map(sum,zip(*matrix)))
        if all(x<=c for x,c in zip(totals,scenario["capacity"])):
            cost = sum(x*p for x,p in zip(totals,scenario["price"]))
            moved = sum(max(x-b,0) for row,base in zip(matrix,task["baseline"]) for x,b in zip(row,base))
            yield [cost,moved], [x for row in matrix for x in row]


def chain(report, events, prefix):
    rows = report["results"]
    same([len(rows),report["consumed"],report["release"]],[len(events),42,"withheld"],"event count")
    token = identity("agent-workspace.v1",report["manifest"])
    seen, retries = {}, []
    for i,(event,row) in enumerate(zip(events,rows)):
        digest = identity("decision.input.v1",event)
        same([row[k] for k in ("index","input","source","id","at","kind")],
             [i,digest,*[event[k] for k in ("source","id","at","kind")]],"host event")
        head = identity("decision.transition.v1",[token,row])
        token = identity("agent.checkpoint.v1",[token,dict(index=i,event=digest),head,row])
        if i==16:
            same(token,prefix,"recovery checkpoint")
        key = (event["source"],event["id"])
        if key in seen:
            j = seen[key]
            same(row["outcome"],dict(status="duplicate",first=j),"retry")
            same(row["state"],rows[i-1]["state"],"duplicate side effect")
            retries.append(i)
        else:
            require(row["outcome"]["status"]!="duplicate","skipped first arrival")
            seen[key] = i
    same([report["checkpoint"],report["state"]],[token,rows[-1]["state"]],"final checkpoint")
    proof = report["proof"]
    same(sorted(proof["axioms"]),["ORProof.Dispatch.admitted","ORProof.Dispatch.retain",
                                 "ORProof.Dispatch.sound","gateChecks","traceSafety"],"gate inventory")
    require(all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in proof["axioms"].values()),
            "unapproved gate dependency")
    raw = {k:v for k,v in report.items() if k not in ("proof","id")}
    same(report["id"],identity("dispatch.receipt.v1",[raw,proof]),"receipt")
    return retries


def assess(facts):
    task, stream, report = (facts[k] for k in ("task","stream","report"))
    same([identity("task",task),identity("events",stream)],[TASK,STREAM],"registered B14 inputs")
    retries = chain(report,stream["events"],facts["prefix"])
    rows = report["results"]
    out = [r["outcome"] for r in rows]
    state = report["state"]
    locks = [row[:] for row in task["locked"]]
    locks[2][1] += 1
    initial = min(score for score,_ in plans(task,"base",task["locked"]))
    best = {}
    for i,case in ((2,"base"),(12,"base"),(22,"loss2"),(23,"late"),(25,"repair2")):
        result = out[i]
        same(result["case"],case,"plan scenario")
        feasible = list(plans(task,case,task["locked"] if i==2 else locks))
        if not feasible:
            same(result["status"],"infeasible","missing shortage")
            continue
        best[i] = min(score for score,_ in feasible)
        proof = result["proof"]
        same([result["status"],proof["score"]],["optimal",best[i]],"plan score")
        require((best[i],proof["point"]["x"]) in feasible,"invalid recovered allocation")
    require(set(best)=={2,12,25},"feasible cases")
    demand = sum(task["demand"])
    short = demand-sum(task["scenarios"]["loss2"]["capacity"])
    late = task["demand"][0]-task["scenarios"]["late"]["capacity"][0]
    require(out[25]["original"]==out[22]["proof"] and out[25]["snapshot"]!=out[22]["snapshot"],
            "original task overwritten")
    checks = {}

    def record(key, reason, positive, negative, independent):
        tests = dict(positive=positive,negative=negative,independent=independent)
        for label,(target,value) in tests.items():
            same(value,target,key+"/"+label)
        checks[key] = dict(reason=reason,checks=tests)

    record("R35","原任务缺产能，延后采购仍误交期。枚举修复成本，两项授权分开核对",
           (["infeasible","infeasible","optimal"],[out[i]["status"] for i in (22,23,25)]),
           ([["missing_procurement"],[["unbound_grant"],["missing_procurement"]]],
            [out[27]["reasons"],facts["forged"]]),
           ([short,late,best[25]],[out[22]["proof"]["shortage"],out[23]["proof"]["shortage"],
                                   out[25]["proof"]["score"]]))
    record("R36","新承诺收紧分配，保留下界并重验旧解。迟到的产能事件只更正对应时段",
           ([locks,True,[1950,2050]],[state["locked"],out[2]["view"]!=out[12]["view"],out[21]["interval"]]),
           (["withheld",["stale_snapshot","infeasible_now"]],[out[18]["status"],out[18]["reasons"]]),
           ([initial,dict(plan="base",lower=initial)],[best[12],out[12]["proof"]["retained"]]))
    record("R37","合成授权后模拟采用，超时重验旧解，失效时转人工，撤销采购后停止沿用",
           (["continue_previous","manual","continue_previous","manual"],[out[i]["status"] for i in (8,20,34,37)]),
           ([["missing_dispatch"],["timed_out"],["missing_procurement"],"expired_snapshot"],
            [out[3]["reasons"],out[33]["reasons"],out[37]["reasons"],out[41]["reasons"][0]]),
           ([[5,14,29],dict(dispatch="repairGrant",procurement="buy"),1],
            [[i for i,x in enumerate(out) if x["status"]=="simulated_adoption"],out[29]["approvals"],
             state["completed"][0][0]]))
    record("Q07","从第十七个事件的检查点恢复，逐行重算日志链，重复确认不重复执行",
           ([True,"withheld"],[facts["restart"],report["release"]]),
           (["E_STALE","E_EVIDENCE","E_DUPLICATE","E_AUTHORITY"],facts["rejected"]),
           ([[6,11],1,True],[retries,sum(map(sum,state["completed"])),out[25]["original"]["snapshot"]==out[22]["snapshot"]]))
    return checks


if __name__ == "__main__":
    criteria_review.main(sys.modules[__name__])
