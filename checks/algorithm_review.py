"""Compare P4 observations with independent finite oracles and pinned rational evidence."""
from fractions import Fraction
from itertools import permutations,product
import json
from pathlib import Path
import sys

from . import criteria_review,theorem_review
from .acceptance import candidate,decision,migration
from .acceptance.oracle import require
from .layer_review import same

ITEMS = tuple("P4-01 P4-02 P4-03 P4-04 P4-05 P4-06 P4-07 R23 R28 R29 R33".split())
PROBE = Path(__file__).with_name("algorithm_observations.py")
REVIEWER = "checks.algorithm_review"
TRUST = ("仅覆盖冻结输入、登记测试和指定变换方向。依赖宿主、Python 翻译及登记的 Lean 工具链，"
         "后端报告需重验，有限枚举和单次耗时不推出算法族保证或性能优越性。")
THEOREMS = "d4e40bdc6a15036a9f0c1143d608847f09156207e251318576cf5617c96d7acd"


def allocation_scores():
    """Enumerate order splits before encoding, including ties on the primary cost."""
    rows = [row for row in product(range(3),repeat=4) if sum(row)==2]
    base = ((2,0,0,0),(1,1,0,0),(0,2,0,0))
    exact,relaxed,restricted = [],[],[]
    for plan in product(rows,repeat=3):
        totals = list(map(sum,zip(*plan)))
        if plan[0][0]<1 or any(n>cap for n,cap in zip(totals,(1,3,2,2))):
            continue
        price = sum(n*c for n,c in zip(totals,(1,1,7,3)))
        changes = sum(max(x-y,0) for r,b in zip(plan,base) for x,y in zip(r,b))
        score = [price,changes]
        relaxed.append(score)
        if plan[0][1]+plan[0][3]:
            continue
        exact.append(score)
        if not totals[3]:
            restricted.append(score)
    return [min(exact),len(rows)**3,len(exact)],min(relaxed),min(restricted)


def flow_minimum():
    candidates = []
    for a,b,c,d,e in product(range(4),range(5),range(3),range(3),range(4)):
        if a+b==4 and c+d==a and e==b+c and d+e==4:
            candidates.append((a+3*b+c+5*d+e,dict(f=[a,b,c,d,e])))
    return min(candidates,key=lambda x:x[0])


def tours():
    distances = [(0,6,7,7,9),(6,0,7,6,7),(7,7,0,9,10),(7,6,9,0,6),(9,7,10,6,0)]
    def price(route):
        return sum(distances[i][j] for i,j in zip(route,route[1:]+route[:1]))
    best = min(price((0,)+perm) for perm in permutations(range(1,5)))
    expected = []
    for center in ([0,2,1,4,3],[0,1,3,4,2]):
        neighbors = [center[:i]+center[i:j+1][::-1]+center[j+1:]
                     for i in range(1,4) for j in range(i+1,5) if (i,j)!=(1,4)]
        require(min(map(price,neighbors))>=price(center),"not a local optimum")
        costs = [] if expected else [price([0,1,2,3,4]),price([0,2,1,3,4])]
        expected.append([center,costs+[price(center)],len(neighbors),"proved","open"])
    require(expected[0][1][-1]==best<expected[1][1][-1],"local/global distinction")
    return best,expected


def linear_evidence(observed):
    record = decision._read(candidate.EVIDENCE/"bcee359"/"theorems.json",THEOREMS)
    same(record["binding"]["commit"],migration.CLIENT_FIX,"theorem candidate")
    same(criteria_review.sources(theorem_review)["theorem_review.py"],
         record["source"]["theorem_review.py"],"rational verifier source")
    facts = record["facts"]
    linear = facts["linear"]
    digest = decision.digest(json.dumps(linear["certificate"],sort_keys=True).encode())
    same(observed["certificate"],digest,"different analysis certificate")
    sizes = theorem_review.reprice(linear,facts["proof"]["bindings"])
    same(linear["abstract"],[{"rat":[1,3]},False,"needs_concretization",False],"abstract point")
    same(linear["witness"],[True,"open",True,{"n":3,"p":[1,1,2]},[0,1,0],{"rat":[1,3]}],"concrete point")
    return linear["result"],sizes


def assess(facts):
    rows = {}
    def record(key,reason,positive,negative,independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for k,(expected,observed) in checks.items():
            same(observed,expected,key+"/"+k)
        rows[key] = dict(reason=reason,checks=checks)

    def bounds(lower,upper):
        return dict(lower=lower,upper=upper)

    p,s,t = facts["pack"],facts["search"],facts["tour"]
    weights,values = (2,3,4,5,9),(3,4,5,8,10)
    dot = lambda a,b:sum(x*y for x,y in zip(a,b))
    bits = list(product((0,1),repeat=5))
    value,point = max((dot(x,values),x) for x in bits if dot(x,weights)<=10)
    jobs = (3,3,2,2,2)
    time = min(max(dot(x,jobs),sum(jobs)-dot(x,jobs)) for x in bits)
    optimum,centers = tours()
    trees = {}
    impossible = next((x for x in range(6) if 2*x==5),None)
    for name,v,lo,hi in (("schedule",time,3,7),("knapsack",value,12,27),("tsp",optimum,7,35),
                         ("impossible",impossible,None,None)):
        trees[name+"-fast"] = [bounds(lo,hi),"feasible" if v is not None else "infeasible","open"]
        trees[name+"-exact"] = [bounds(v,v),"optimal" if v is not None else "infeasible","open"]
    record("P4-01","重放八份归档证书，独立穷举四个实例，要求所有并列解时等号界不能关闭证明",
           (trees,s["trees"]),("E_COVERAGE",s["closed"]),([{"x":0},{"x":1}],s["ties"]))
    task = "8ec096e4f71a9af9e15d01810100e339bb9ed4631a6011ae3cbd7ece1eacaf70"
    paths = dict.fromkeys(("boxes","knapsack_dp"),[task,"execution_checked",value,point])
    record("P4-02","背包分支与动态规划共用契约，逐点对照目标和解，单件重复使用触发断言",
           (paths,p["paths"]),(["E_ASSERT",False],p["reuse"]),(3,p["single"]))
    lp = facts["lp"]
    def rational(q):
        if type(q) is int:
            return Fraction(q)
        n,d = q["rat"]
        require(type(n) is type(d) is int and d>0,"invalid rational")
        return Fraction(n,d)
    y,*z = map(rational,lp["dual"])
    require(len(z)==5 and min([y,*z])>=0 and all(w*y+b>=v for w,b,v in zip(weights,z,values)),
            "dual constraints")
    dual = 10*y+sum(z)
    require(dual==value,"nonzero dual gap")
    record("P4-03","独立重算有理对偶约束和目标，最大化时只回传上界，错偏移与缺失映射均拒绝",
           ([bounds(None,value),None],[lp["bounds"],lp["point"]]),(["E_MAPPING","E_MISSING"],lp["denied"]),
           ({"rat":[-dual.numerator,dual.denominator]},lp["lower"]))
    record("P4-04","对照两条路线的完整邻域与全部定起点排列，局优点可严格劣于全局最优点",
           (centers[0],t["best"]),("E_SCOPE",t["changed"]),(centers[1],t["local"]))

    chain = facts["chain"]
    cost,x = min((6*(x+4)+13,x) for x in range(1,4))
    scale,offset = 2*3,2*5+3
    loss = Fraction(6,5)
    shift = (1-loss)*offset
    exact = ([bounds(cost,cost),dict(x=x),[3*5+5,scale*5+offset],"optimal"],chain["exact"])
    partial = ([bounds(cost,None),None,["lower"]],chain["partial"])
    blocked = (["E_TRANSFER"]*3,chain["blocked"])
    approx = ([bounds(cost,scale*6+offset),dict(scale={"rat":[loss.numerator,loss.denominator]},
               offset={"rat":[shift.numerator,shift.denominator]})],chain["loss"])
    record("P4-05","复合恢复后在原契约重查，删恢复仅保留下界，近似损失保留偏移",exact,partial,approx)
    record("R23","核对两步反向恢复，单向数据不能推出最优、等价或近似损失",exact,blocked,approx)

    b = facts["backend"]
    price,flow = flow_minimum()
    solver = (["sat",True,flow,"optimal",bounds(price,price)],b["solver"])
    floating = (["reported_optimal",True,flow,"feasible",bounds(None,price)],b["fractional"])
    invalid = ([dict(x=1),0,1,"rejected","unknown",None,None],b["rejected"])
    interval = (["optimal",True,None,"unknown",bounds(None,None)],b["interval"])
    record("P4-06","实际求解流模型并据守恒与容量枚举核价，后端浮点最优声明仅恢复可行点",solver,invalid,floating)
    record("R33","保留原始状态，取整后违反原约束或区间无法唯一恢复时均不签发解",floating,invalid,interval)
    result,sizes = linear_evidence(facts["linear"])
    record("P4-07","重新生成分析证书与 P3 固定记录逐字节核对，复算六组有理组合，区分抽象点与具体执行",
           (["kernel_transfer_checked",{"rat":[4,3]},"open"],result),
           ("E_COMBINATION",facts["linear"]["denied"]),([3,3,8,7,8,8],sizes))

    a = facts["allocation"]
    direct,relaxed,restricted = allocation_scores()
    routes = dict(unit_flow=["optimal",direct[0],direct[0]],omit_deadlines=["unknown",relaxed,None],
                  restrict_routes=["feasible",None,restricted])
    fields = {"direct","source"} | {name+"/"+op for name in routes for op in ("model","solve","check")}
    require(set(a["ns"])==fields and all(type(v) is int and v>0 for v in a["ns"].values()),"timing coverage")
    record("R28","精确流、无交期松弛、限路线分别回传双界、下界、上界，禁止反用受限模型",
           (routes,a["routes"]),("E_TRANSFER",a["misuse"]),(direct,a["direct"]))
    record("R29","记录原模型规模及各路线建模、求解、核验耗时，新增联动约束后旧匹配被拒绝",
           ([12,35,72,[]],a["shape"]),("E_SUPPORT",a["changed"]),(routes,a["routes"]))
    return rows


if __name__=="__main__":
    criteria_review.main(sys.modules[__name__])
