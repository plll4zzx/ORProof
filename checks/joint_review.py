"""Check whether revised and retrieved arguments still prove the original claim."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

from . import criteria_review
from .acceptance.oracle import require
from .layer_review import same

ITEMS = tuple("P5-04 P5-05 P5-07 R24 R30 R43 R44".split())
PROBE = Path(__file__).with_name("joint_observations.py")
REVIEWER = "checks.joint_review"
TRUST = ("限已知任务与登记路线。使用给定提案模拟 Agent 输入，提案来源标签不证明实际作者或新颖性。"
         "依赖宿主、Python 翻译及 Lean 工具链，保留各路线自身的证明范围。")


def triangle():
    def cost(point):
        return sum(x*y for x,y in zip(point,[1,Fraction(3,2),2]))
    points = [x for x in product((0,1),repeat=3) if all(x[i]+x[j]>=1 for i,j in ((0,1),(0,2),(1,2)))]
    best = min(map(cost,points))
    def route(point):
        require(tuple(point) in points and cost(point)<=2*best,"invalid vertex cover")
        value = Fraction(cost(point))
        return ["proved",True,point,{"rat":[value.numerator,value.denominator]},
                "kernel_ratio_checked","instance",True]
    return [route([1,1,1]),route([1,1,0]),route([1,1,0])]


def production(fee):
    # Order H must complete in shift one. The first regular unit is locked to H.
    splits = [row for row in product(range(3),repeat=4) if sum(row)==2]
    scores = []
    for h,b,c in product(splits,repeat=3):
        if h[0]<1 or h[1] or h[3]:
            continue
        n1,n2,x1,x2 = [sum(col) for col in zip(h,b,c)]
        if n1>1 or n2>3 or max(x1,x2)>2:
            continue
        kept = h[0]+min(b[0],1)+min(b[1],1)+c[1]
        scores.append([n1+n2+7*x1+3*x2+fee*int(x1>0),6-kept])
    return min(scores)


def assess(facts):
    rows = {}
    def record(key,reason,positive,negative,independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for k,(expected,observed) in checks.items():
            same(observed,expected,key+"/"+k)
        rows[key] = dict(reason=reason,checks=checks)
    cover,fee,knowledge,study = (facts[k] for k in ("cover","fee","knowledge","study"))
    specification = [{"kind":"feasible"},{"kind":"ratio","amount":2,"reference":"optimum"}]
    same(cover["task"],["human",True,specification],"changed cover task")
    proofs = (triangle(),cover["proofs"])
    fallback = (["apply/dual.1","blocked","proved","E_REPLAY"],cover["withdrawn"])
    record("P5-04","撤回舍入路线的最优性前提后保留界，切换到原始对偶并再次检查原保证",
           (["apply/round.0",1],cover["initial"]),fallback,proofs)
    record("R24","模拟 Agent 提案并记录宿主核验，两个不同的覆盖点均满足原实例二倍保证",
           (["agent","host"],cover["origin"]),fallback,proofs)
    base = production(0)
    record("P5-05","固定开班费不改变约束矩阵，旧费用证明失效，分情况求解后在原问题上复核",
           (["apply/unit_flow",base,True,"withheld"],fee["before"]),([True,True,"E_SCOPE"],fee["change"]),
           (["apply/split_activation",production(5),True,"withheld"],fee["after"]))
    checks = [["proposal_only","reserve_floor@1","kernel_checked",demand-regular]
              for demand,regular in ((2,1),(7,4))]
    record("R30","相同备用容量定理分别重放订单和仓储实例，方法携带自证字段时拒绝登记",
           ([True,True],knowledge["shared"]),("E_METHOD",knowledge["forged"]),(checks,knowledge["results"]))
    due,total = 7-3,3-1
    lower = 6+due*(2-1)+total*(6-4)
    same(lower,base[0],"allocation lower bound")
    record("R43","调度与分配复用同一行组合方法，独立计算费用下界，缺交期行时不生成提案",
           ([True,True,"proposed"],study["transfer"][:3]),([["due"],None,"missing_premises"],study["missing"]),
           ([[due,total],6,lower,"E_SCOPE"],study["transfer"][3:]))
    costs = [max(2*sum(x),2*(3-sum(x))) for x in product((0,1),repeat=3)]
    ratio = Fraction(min(costs),3)
    value = {"rat":[ratio.numerator,ratio.denominator]}
    tight = (["kernel_tight_checked","kernel_envelope_checked",value,value,len(costs),True,True],study["tight"])
    coarse = ([["refine"],None,3],study["coarse"])
    attempts = (["unsupported","invalid","parameterizable"],study["attempts"])
    record("P5-07","粗抽象不入选，细化后核对紧界及八种分配，保留两次未成功编辑",tight,coarse,attempts)
    record("R44","固定模板产生同一程序，已给出正确阈值时只归为证明变化",
           (["program",True,"proof",True],study["improvement"]),attempts,
           ([["manual",False],["fixed_template",True]],study["controls"]))
    rows["R44"]["gap"] = "已核对给定样本的修改归因，独立未见任务与资源控制的评估记录仍待核对。"
    return rows


if __name__=="__main__":
    criteria_review.main(sys.modules[__name__])
