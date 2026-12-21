"""Independently review P2 control flow, search, cost and information restrictions."""
from itertools import product
from pathlib import Path
import sys

from . import criteria_review
from .acceptance.oracle import require
from .layer_review import same

ITEMS = ("P2-01","P2-02","P2-03","P2-04","P2-05","R05","R06","R07","R11","R32","R42")
PROBE = Path(__file__).with_name("program_observations.py")
REVIEWER = "checks.program_review"
TRUST = ("M1 冻结程序、有限输入与指定反例，依赖解释器、计时器和登记的 Lean 工具链。"
         "计量限指令与外部调用，不签发算法族、位复杂度或进程树内存保证。")


def optimum(weights,values,capacity):
    points = [(sum(v*x for v,x in zip(values,bits)),list(bits))
              for bits in product((0,1),repeat=len(weights))
              if sum(w*x for w,x in zip(weights,bits))<=capacity]
    best = max(v for v,_ in points)
    return best,[p for v,p in points if v==best]


def assess(facts):
    s,p = facts["schedule"],facts["pack"]
    programs = p["programs"]
    require(set(programs)=={"knapsack","knapsack_dp","boxes"},"program inventory")
    best,solutions = optimum([2,3,4,5,9],[3,4,5,8,10],10)
    for name,r in programs.items():
        same([r["status"],r["objective"],r["replayed"],r["solver_calls"],r["complexity"]],
             ["execution_checked",best,True,0,"open"],name+"/execution")
        require(set(r["wall_ns"])=={"execute","check_exit"} and
                all(type(v) is int and v>=0 for v in r["wall_ns"].values()),name+"/time")
        same(r["answer"],{"x":solutions[0]},name+"/point")
    common = {r["task"] for r in programs.values()}
    require(len(common)==1 and len(next(iter(common)))==64,"contract")
    expected_costs = [[c,2*(c+1).bit_length()-1,c+1,2*(c+1),optimum([2,5],[5,7],c)[0]]
                      for c in (0,2,7,16,31,64)]
    same(p["costs"],expected_costs,"table cost")
    same(s["missing"],["E_EXIT","/body"],"deleted exit")
    same(s["undefined"],["E_UNBOUND","/body/1/2"],"undefined value")
    same(s["no_action"],["E_NO_ACTION","E_RANK"],"absent action or nondecreasing fallback")
    same(p["branch"],["E_EVIDENCE","/certificate/events/0"],"missing child")
    same(p["frontier"],[["E_EVIDENCE","/certificate/frontier"],["E_COVERAGE","/search/exit"]],"frontier")
    same(s["leaks"],[["E_VISIBILITY",0,[]]]*2,"future access")
    same(s["charges"],[[n,n,{"m":[0]*4},True] for n in (1,4)],"cache accounting")
    rows = {}

    def record(key,reason,positive,negative,independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for k,(expected,observed) in checks.items():
            same(observed,expected,key+"/"+k)
        rows[key] = dict(reason=reason,checks=checks)

    early = (["state","if","return"],s["early"])
    fixed = (["instance_checked",1],s["fixed"])
    choices = (["counterexample","complete",[[[0],"counterexample"],[[1],"execution_checked"]]],s["all_paths"])
    hidden = ("E_VISIBILITY",s["hidden"])
    rank = (["E_RANK","/procedures"],p["missing_rank"])
    answers = ([best]*3,[r["objective"] for r in programs.values()])
    partial = (["partial_checked",{"lower":best,"upper":27},3],p["cutoff"])
    costs = (expected_costs,p["costs"])
    prefix = (["prefixes_checked",3,[1,1,1],"open"],s["prefix"])
    future = ([["E_VISIBILITY",0,[]]]*2,s["leaks"])
    charges = ([[1,1],[4,4]],[r[:2] for r in s["charges"]])
    record("P2-01","两种前端产生相同义务，空输入提前返回，同时更新读取旧值，拒绝冲突和未定义读取",
           ([True,True],s["same"]),(["E_ALIAS",False],s["conflict"]),({"m":[0,1]},s["parallel"]))
    record("P2-02","固定选择器与任意动作分验，拒绝无合法动作、回退不递减及越权读取",
           fixed,(["E_NO_ACTION","E_RANK"],s["no_action"]),hidden)
    record("P2-03","限额退出保留三个未解区域，缺少子分支或伪造搜索结束时重放失败",
           partial,([["E_EVIDENCE","/certificate/frontier"],["E_COVERAGE","/search/exit"]],p["frontier"]),answers)
    record("P2-04","对六种容量重算表更新次数及输入位长，分别核对求解调用、执行和检查耗时",
           costs,([["E_RESOURCE",55,False]]*2,p["excess"]),answers)
    record("P2-05","不同未来输入共享已见决策，缓存和直接调用均不能读取未来，预处理照常计费",
           prefix,future,charges)
    record("R05","构造程序、递归和搜索共用语言，删除递归度量后拒绝编译",early,rank,answers)
    record("R06","固定选择通过时另一允许动作仍有反例，完整枚举两条执行路径",fixed,choices,hidden)
    record("R07","未填位置仅阻塞被访问分支，删除出口及破坏递减量时定位到程序路径",
           early,(["E_RANK","/body/5/3"],s["rank"]),(["blocked","execution_checked",True],s["hole"]))
    record("R11","递归、分支搜索和动态规划共用任务，TSP 邻域采样无法证明完整局优",
           answers,(["open",["E_COVERAGE","/neighborhood"]],p["sample"]),(1,len(common)))
    record("R32","表更新随数值容量增长，二进制编码长度另算，终止后复杂度仍开放",
           (130,p["costs"][-1][3]),("open",programs["knapsack_dp"]["complexity"]),costs)
    record("R42","比较三个相同前缀，未来数据在缓存查询与直接调用前均被拦截",prefix,future,charges)
    return rows


if __name__=="__main__":
    criteria_review.main(sys.modules[__name__])
