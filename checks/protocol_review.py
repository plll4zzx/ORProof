"""Review agent permissions, replay and evidence after a host restart."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

from . import criteria_review
from .acceptance.oracle import require
from .layer_review import same

ITEMS = tuple("P6-01 P6-02 P6-03 P6-04 R16 R17 R18 Q04".split())
PROBE = Path(__file__).with_name("protocol_observations.py")
REVIEWER = "checks.protocol_review"
TRUST = ("限登记任务、协议版本、两次客户端实验与宿主检查路径。依赖外部检查点、宿主与 Lean 工具链。"
         "只观察回归工作进程的峰值内存，不核定整棵进程树的资源限制。")


def actions(count=0):
    # Enumerate the legal transitions on capacity four, with nonzero increments.
    possible = [v for v in (1,2) if count+v<=7 and 2*(count+v)<=4]
    if not possible:
        return [[]]
    return [[step,*tail] for step in possible for tail in actions(count+step)]


def metrics(i):
    values = []
    for mode in ("hot","cold"):
        r = i[mode]
        require(all(type(r[x]) is int and r[x]>0 for x in ("elapsed_ns","worker_ns","peak_worker_bytes"))
                and r["elapsed_ns"]>=r["worker_ns"],"incomplete measurements")
        values.append([r[k] for k in ("goals","paths","reused","kernel_calls","interruption")])
    return values


def assess(facts):
    rows = {}
    def record(key,reason,positive,negative,independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for k,(expected,observed) in checks.items():
            same(observed,expected,key+"/"+k)
        rows[key] = dict(reason=reason,checks=checks)
    e,i,r,a = (facts[k] for k in ("edit","incremental","repair","research"))
    permissions = ("contract","assumptions","rules","trust","reference","budget","evaluation")
    denied = (dict.fromkeys(permissions,["rejected","E_PERMISSION",True]),e["denied"])
    stale = (["rejected","E_STALE",True],e["stale"])
    changed = (["ok",True,"open","ok",True,True],e["change"])
    explain = ([["preference"],"/body/9/4/3/4"],e["explain"])
    record("P6-01","受保护字段和合法偏好混合提交时整次拒绝，定位编辑点并验证撤销后的游标",
           changed,denied,explain)
    record("R18","拒绝过期补丁与七类越权修改，失败不改变头版本、游标或额度",changed,stale,denied)

    legal = actions()
    optimum = max(x for x in range(8) if 2*x<=4)
    require(all(sum(path)==optimum for path in legal),"bad transition oracle")
    selected = ([min(legal),max(legal)],i["choices"])
    same(i["status"],["proved","proved","equal"],"different checked results")
    reuse = ([True,True,True,False,True],i["reuse"])
    invalid = (dict(direction=[0,"equal","refuted"],trust=[0,"equal","open"],rule=[0,"equal","proved"]),
               i["invalid"])
    calls = ([[7,len(legal),7,0,None],[7,len(legal),0,1,None]],metrics(i))
    record("P6-02","按修订重算偏好，改方向、规则或信任策略时不复用，逐次与冷重验核对",
           reuse,invalid,calls)
    record("R16","偏好修改改变默认动作并沿用有效证明，任务语义变化后必须重验",reuse,invalid,selected)
    record("Q04","对照同一修订的工作进程峰值、耗时、目标数和内核调用",calls,invalid,selected)
    rows["Q04"]["gap"] = "已对照两个工作进程的统计，尚缺宿主与 Lean 总峰值及完整求解调用统计。"

    failed = (["E_DECREASE","refuted",["guard.3"],0,True,"replayed"],r["failed"])
    paused = (["paused",True,[legal[1]],"budget"],r["paused"])
    resume = (["verified",True,True,"proved","equal",len(legal),None,"open"],r["resumed"])
    fixed = (["execution_error","instance_checked","instance_checked"],r["regression"])
    record("P6-03","真实客户端跨进程恢复修订与未探索分支，重放零步长失败后重新检查两条路径",
           resume,failed,paused)
    record("R17","仅凭结构化诊断找到递减失败的动作和可写节点，修订后同例重验成功",fixed,failed,explain)

    costs = [max(2*sum(p),2*(3-sum(p))) for p in product((0,1),repeat=3)]
    factor = Fraction(min(costs),3)
    ratio = {"rat":[factor.numerator,factor.denominator]}
    same(a["threshold"],{"rat":[2,3]},"changed threshold")
    bounds = (["kernel_tight_checked",ratio,ratio,{"rat":[0,1]},"attained",True,[],"open"],a["bounds"])
    record("P6-04","研究客户端从未解目标恢复，核对原反例、细化和相对固定参照的紧界",
           bounds,({"n":3,"p":[1,1,2]},a["counterexample"]),([True,True,3],a["resumed"]))
    return rows


if __name__=="__main__":
    criteria_review.main(sys.modules[__name__])
