"""Check what the guarantee implies, which edits survive and how a proven revision wins."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

from . import criteria_review
from .acceptance.oracle import require
from .layer_review import same

ITEMS = tuple("P5-01 P5-02 P5-03 R12 R13 R14 R15".split())
PROBE = Path(__file__).with_name("synthesis_observations.py")
REVIEWER = "checks.synthesis_review"
TRUST = ("限登记的充分条件、调度编辑空间和一次冻结实验，信任 Python 翻译及 Lean 工具链。"
         "耗费以解释器读取次数计，留出结果不证明分布外性能或全体算法最优性。")
TASK = "4b1dea57edca08252d6f54998fb6df5807a4c4cabd4176eff1c387736dd97414"
BASE = "1ab1e9038525c5e6b01c0c8983780376423880a08854517c2e6cf17fa4b23a33"
SCAN = "4430ef1f11131fc19d22b4ca579437c0b6fe1b773699bafceba7894f4428a17b"
FIXED = "fa83557a24768cb3789f731edc99bb4cb65e8a0310f3839762b417a02f31310a"
WINNER = "bf640914c032bf129dfbf9a313f2c980f177bc8f674d8d6f18409ff44ac43939"
ALTERNATE = "e3d16309bc4853f12637ba7862b0e447a38ecf4fb7cb92ac11097a6ea90d8036"
PROGRAMS = {WINNER:"dbd580ed48abc504d7742a096b0baa2fe0e9a0da111f62c0b267c28b38b89678",
            FIXED:"513aa31cd949a5ada646f3178f3de55d0c9f3e37a03444c33c5fe74f53bd7a8b"}
TRAIN = ([1,1,2],[2,2,2],[])
HOLD = ([4,5,2,2],[0,3,2,1],[3,1,2,2,5])
TRAIN_IDS = ["9c7820501dfa6923317fba73ccbe5d78eb1812a9287cb41869c518ccc0379a8b",
             "b002cd8d0cbae22167ccbcd69c96a74ca926d2fd537bdac33f9aff6915fb971e",
             "8a67f0ba43e90a38a14071808a24056340e272aa3c1d1def1c665d979865f3eb"]
HOLD_IDS = ["ff8cbd7b3258ac2624a7077939f383456a825a712dbf6f6d4193d52a9d650b6b",
            "5952716b2b727d6c43af6fc5f9d04193f5d8664c0401682868dbdd69231b64ff",
            "aaca8bbe2aa1d53a4bebc83b48f818fb73ed70a032c081dceaf7e6144139c697"]


def rat(value):
    return {"rat":[value.numerator,value.denominator]}


def conditions():
    # Solve 1+t/2 <= ratio and 2-t <= ratio on [0,1].
    optimum = Fraction(2,3)
    floor = 1+optimum/2
    require(floor==2-optimum,"envelope intersection")
    rows = []
    for ratio in (Fraction(5,4),Fraction(4,3),Fraction(7,5)):
        lo,hi = max(0,2-ratio),min(1,2*(ratio-1))
        intervals = [[rat(lo),rat(hi)]] if lo<=hi else []
        rows.append([rat(ratio),"sufficient",rat(floor),intervals,
                     "projection_checked" if intervals else "blocked",False,"open"])
    return rows


def outcomes(jobs,move=True):
    """Enumerate assignments to least-loaded machines in execution order."""
    base = max([*jobs,(sum(jobs)+1)//2])
    order = list(jobs)
    if move:
        pos = next((j for j,v in enumerate(order) if 3*v>2*base),None)
        if pos is not None:
            order.insert(0,order.pop(pos))
    legal = {}
    for choices in product((0,1),repeat=len(jobs)):
        loads = [0,0]
        for duration,machine in zip(order,choices):
            if loads[machine]>loads[1-machine]:
                break
            loads[machine] += duration
        else:
            legal[choices] = max(loads)
    return legal


def metrics(instances,paths):
    same(len(paths),len(instances),"trial coverage")
    total,reads = 0,0
    for data,run in zip(instances,paths):
        same(sorted(x for x,_ in run),sorted(outcomes(data).values()),"allowed path outcomes")
        require(all(type(count) is int and count>0 for _,count in run),"invalid reads")
        total += max(x for x,_ in run)
        reads += max(y for _,y in run)
    return dict(objective=rat(Fraction(total,len(paths))),reads=rat(Fraction(reads,len(paths))))


def verify_round(s):
    policy = dict(schema="orproof.evaluation.v1",task=TASK,training=TRAIN_IDS,held_out=HOLD_IDS,
                  limits=dict(candidates=5,paths=1000,fuel=100000,limit=100000),
                  comparison="lexicographic",metrics=["objective","reads"],aggregation="mean_of_worst_paths")
    same(s["policy"],policy,"predeclared evaluation")
    same(s["excluded"],dict.fromkeys((BASE,SCAN,ALTERNATE),"refuted"),"exclusions")
    same(set(s["proofs"])==set(PROGRAMS),True,"proof coverage")
    for key,program in PROGRAMS.items():
        same(s["proofs"][key]["check"],["proved",TASK,program,"kernel_derivation_checked",rat(Fraction(4,3))],
             "proof and candidate")
    scores = {key:metrics(TRAIN,v["paths"]) for key,v in s["proofs"].items()}
    same(s["scores"],scores,"training aggregation")
    same(scores,{k:dict(objective=rat(2),reads=rat(Fraction(count,3)))
                 for k,count in ((FIXED,347),(WINNER,338))},"training costs")
    order = sorted(scores,key=lambda k:tuple(Fraction(*scores[k][m]["rat"]) for m in policy["metrics"])+(k,))
    same(s["ranking"],order,"training order")
    same(s["inputs"],[dict(n=len(data),p=data) for data in HOLD],"held out targets")
    same(list(s["trials"]),order[:1],"only selected revision may run")
    trial = s["trials"][order[0]]
    same(trial["metrics"],metrics(HOLD,trial["paths"]),"held out aggregation")
    same(s["status"],["evaluated",True,True,"open"],"result scope")
    return order[:1],trial["metrics"]


def assess(facts):
    rows = {}
    def record(key,reason,positive,negative,independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for k,(expected,observed) in checks.items():
            same(observed,expected,key+"/"+k)
        rows[key] = dict(reason=reason,checks=checks)
    p,q,s = facts["parameters"],facts["queue"],facts["selection"]
    points = (conditions(),p["points"])
    withdrawn = (["E_SCOPE"]*5,p["withdrawn"])
    target = ("8da5eac769c403d273a6167d9ce55832ff484dcaff6c3cda6479247a38cf3381",p["target"])
    goals = ["firstOK","ledgerOK","monotoneOK","orderOK","permutationOK","scanOK","updateOK"]
    sources = (dict.fromkeys(("largeLeft","largeRight"),[goals,8]),p["sources"])
    record("P5-01","停用预设乘子，独立求交三个比例目标的充分区间，撤回五类来源均使旧推导失效",
           points,withdrawn,target)
    record("R12","核对两个大作业分支的前提和义务，较强目标缺少充分条件时保留程序定理开放",
           sources,withdrawn,points)
    before,after = outcomes(TRAIN[0],False),outcomes(TRAIN[0])
    path = (0,1,0)
    gap = before[path]-Fraction(4,3)*2
    require(path not in after and gap>0,"old path still available or not a counterexample")
    revisions = ([["seed","refuted",BASE,None,12,list(before.values())],
                  ["agent","refuted",SCAN,BASE,23,list(before.values())],
                  ["derived","screened",FIXED,SCAN,23,list(after.values())]],q["path"])
    same(q["target"],FIXED,"wrong revision target")
    prefix = (["paused",2,1,True],q["prefix"])
    witness = ([list(path),rat(gap),True,"E_ACTION","open"],q["witness"])
    hint = ([rat(Fraction(1,3)),False,None,"screened","unmatched"],q["abstract"])
    record("P5-02","新增预处理并修改取作业顺序，暂停后恢复与冷运行一致，抽象违例不能淘汰候选",
           revisions,hint,prefix)
    record("R13","新增传递下标的子程序并重查，未获得族证明。预处理修改改变控制流",
           (["screened","open","open"],q["helper"]),witness,revisions)
    record("R14","对原程序重放真实反例，修订后旧动作不可用，独立枚举新输入路径",
           witness,hint,revisions)
    selected,held = verify_round(s)
    choice = (selected,s["selected"])
    blocked = (["E_SCOPE","E_ROUND",1],s["blocked"])
    record("P5-03","五项候选中三项被反驳，两项先通过内核再比较，队列结束仍保留算法类开放",
           choice,blocked,(["queue_exhausted",5,[],"open"],s["stop"]))
    record("R15","冻结后只读取一次留出集。逐实例先取最坏路径再平均，复算排序及留出结果",
           choice,blocked,(dict(objective=rat(Fraction(17,3)),reads=rat(Fraction(670,3))),held))
    return rows


if __name__=="__main__":
    criteria_review.main(sys.modules[__name__])
