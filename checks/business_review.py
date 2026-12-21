"""Reconstruct B14 clause attribution and input scope without importing the candidate."""
from copy import deepcopy
from pathlib import Path
import sys

from . import criteria_review
from .acceptance.oracle import identity, require
from .dispatch_review import TASK
from .layer_review import same

ITEMS = ("R26","R27")
PROBE = Path(__file__).with_name("business_observations.py")
REVIEWER = "checks.business_review"
TRUST = ("仅核对 B14 合成快照的整表来源、量纲、有效期、解释与审批标记。"
         "来源由输入声明，未核实现场数据、单位换算或真实批准人。")


def trace(task, facts):
    forms = facts["forms"]
    same(sorted(forms),["allocation","flow","no_deadline"],"models")
    binding = facts["binding"]
    same(identity("projection",binding),"5a75c63f8259fe540880a9e48ae963897c76608cc977601216e4d5320d8097e5",
         "two-period projection")
    expected = {}
    for role,key in task["roles"].items():
        rule = dict(task["rules"][key],key=key)
        for model,form in forms.items():
            same(sorted(form["rules"]),sorted(task["rules"]),model)
            link = form["rules"][key]
            same(link["rule"],rule,model+"/rule")
            same(sorted(link["rows"]),sorted(k for k,v in form["rows"].items() if key in v),model+"/inverse")
            require(link["rows"] or (model=="no_deadline" and role=="deadline"),"missing rows")
            same(link["original_terms"],forms["allocation"]["rules"][key]["rows"],model+"/terms")
        for case in binding["scenarios"]:
            name = case["name"]+"/"+role
            part = facts["projected"][name]
            same([part[k] for k in ("scenario","role","rule","source","original_terms")],
                 [case["name"],role,rule,"/rules/"+key,link["original_terms"]],name)
            expected[name] = key
    same(sorted(facts["projected"]),sorted(expected),"clause inventory")
    for form in forms.values():
        require(all(keys and len(keys)==len(set(keys)) and set(keys)<=task["rules"].keys()
                    for keys in form["rows"].values()),"row without source")
    rebound = deepcopy(binding)
    changed = dict(task["rules"]["BR03"],approval="unconfirmed",key="BR03")
    rebound["rules"]["deadline"]["digest"] = identity("rule",changed)
    same(facts["rebound"],rebound,"stale approval test")
    return len(expected)


def assess(facts):
    task = facts["task"]
    same(identity("task",task),TASK,"registered task")
    count = trace(task,facts)
    # Check the proposed allocation in the original time units.
    recovery = facts["recovery"]
    x = recovery["point"]["x"]
    shifts = task["shifts"]
    m,n = len(task["orders"]),len(shifts)
    require(len(x)==m*n and all(type(v) is int and v>=0 for v in x),"allocation")
    same([sum(x[i*n:i*n+n]) for i in range(m)],task["demand"],"demand")
    scenario = task["scenarios"]["late"]
    totals = [sum(x[j::n]) for j in range(n)]
    require(all(a<=b for a,b in zip(totals,scenario["capacity"])),"capacity")
    require(all(a>=b for a,b in zip(x,sum(task["locked"],[]))),"locks")
    late = ["/constraints/"+str(m+n+i) for i,v in enumerate(x)
            if v and shifts[i%n]>task["deadlines"][i//n]]
    require(late,"missing violation")
    forms = facts["forms"]
    rows = {}
    def record(key, reason, positive, negative, independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for label,(target,value) in checks.items():
            same(value,target,key+"/"+label)
        rows[key] = dict(reason=reason,checks=checks)
    record("R26","反查三个模型和两种情景的条款。交期放松后定位原任务违例，未确认解释即使重绑仍拒绝",
           ([12,"encoded","relaxed"],[count,*[forms[k]["rules"]["BR03"]["treatment"]
                                             for k in ("flow","no_deadline")]]),
           ([["E_MISSING","/rules/BR03"],[["BR03"],"withheld",["E_PROJECTION","/rules/deadline"]]],
            [facts["omitted"],facts["pending"]]),
           (["infeasible","unknown",False,["BR03"],late],
            [facts["original"],facts["claim"],recovery["feasible"],recovery["failed_rules"],recovery["failed_terms"]]))
    context = {k:v for k,v in task.items() if k!="scenarios"}
    base = task["scenarios"]["base"]
    same(base["capacity"],[3,3,0,0],"known zero capacity")
    expected = {}
    for kind in ("synthetic","observed","forecast"):
        source = dict(task["provenance"],kind=kind)
        snap = identity("allocation.snapshot.v1",[dict(context,provenance=source),"base",base,None])
        expected[kind] = [snap,"optimal",source,task["units"],"withheld"]
    rejected = facts["rejected"]
    record("R27","零产能可用，空缺、错单位、窗口外、缺版本及错误维度均拒绝。重算三类来源各自的快照",
           (expected,facts["inputs"]),
           (dict(unit=["E_UNIT","/units/capacity"],missing=["E_TYPE","/scenarios/base/capacity/2"],
                 shape=["E_SHAPE","/scenarios/base/capacity"],kind=["E_SOURCE","/provenance/kind"],
                 version=["E_VERSION","/revision"],early=["E_STALE","/scenarios/base/as_of"],
                 expired=["E_STALE","/scenarios/base/as_of"]),rejected),
           (3,len({v[0] for v in facts["inputs"].values()})))
    return rows


if __name__ == "__main__":
    criteria_review.main(sys.modules[__name__])
