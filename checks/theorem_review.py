"""Review P3 graph, kernel evidence, algorithm bounds, implementation and reuse."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import posixpath
import re
import sys

from . import criteria_review
from .acceptance import decision, migration
from .acceptance.oracle import identity, require
from .layer_review import same

ITEMS = ("P3-01","P3-02","P3-03","P3-04","P3-05","R08","R09","R10","R22","R38","R39","R40","R41")
PROBE = Path(__file__).with_name("theorem_observations.py")
REVIEWER = "checks.theorem_review"
TRUST = ("限定 M1 已登记的程序、规则和变换。信任 Python 解析与定理翻译、宿主和 Lean 内核。"
         "普遍结论限声明的后端语义与参照，Python 解释器及二进制实现对应仍开放。")
BRANCHES = ("empty","zero","first","small","largeLeft","largeRight")
JOBS = ([],[0,0,0],[2,2,2],[1,1,1,4],[3,2,3,1],[2**80])


def schedules(jobs):
    """Enumerate legal least-loaded choices directly, including both sides of ties."""
    bound = max([*jobs,(sum(jobs)+1)//2])
    order = list(range(len(jobs)))
    first = next((i for i,p in enumerate(jobs) if 3*p>2*bound),None)
    if first is not None:
        order.remove(first)
        order.insert(0,first)
    paths = []
    for choices in product(range(2),repeat=len(jobs)):
        loads,decision_vector = [0,0],[0]*len(jobs)
        for index,side in zip(order,choices):
            if loads[side]>loads[1-side]:
                break
            loads[side] += jobs[index]
            decision_vector[index] = side
        else:
            cost = max(loads)
            require(3*cost<=4*bound and (bound or not cost),"invalid sample ratio")
            paths.append([list(choices),decision_vector,cost])
    return paths


def best_cost(jobs):
    return min(max(left,sum(jobs)-left) for left in (
        sum(x*v for x,v in zip(bits,jobs)) for bits in product((0,1),repeat=len(jobs))))


@lru_cache(maxsize=1)
def source_pins():
    tree = migration._read(migration.CLIENT_FIX)
    return {path:decision.digest(raw.replace(b"\r\n",b"\n")) for path,raw in tree.items()
            if path.startswith(("formal/","core/","frontends/","library/","examples/program/"))}


def graph_check(proof,program_sha):
    graph = proof["graph"]
    scope = graph["scope"]
    bindings = proof["bindings"]
    pins = source_pins()
    same(program_sha,pins["examples/program/move_first.orp"],"program source")
    for name,pin in scope["sources"].items():
        path = posixpath.normpath("formal/"+name)
        same(pin,pins[path],"frozen dependency "+name)
    require({"ORProof/Allocation.lean","ORProof/Performance.lean","ORProof/Audit.lean",
             "../library/move_first.py","../library/performance.py","../core/program/lower.py",
             "../frontends/program_text.py"}<=scope["sources"].keys(),"missing graph inputs")
    same([scope["domain"],scope["actions"],scope["selector"]],["family","all",None],"quantifiers")
    for key in ("program","task","contract","reference"):
        same(scope[key],bindings[key],"binding "+key)
    same([row["branch"] for row in scope["paths"]],list(BRANCHES),"path partition")
    source,appendix = proof["source"],proof["appendix"]
    same(decision.digest(source.encode()),scope["target_sha256"],"Lean target")
    same(decision.digest((source+appendix).encode()),proof["digest"],"composition")
    require("binary n m ∧ 3 * objective n p m ≤ 4 * lowerBound n p" in source and
            "lowerBound n p = 0 → objective n p m = 0" in source,"zero or ratio")
    code = source.splitlines()
    seen = set()
    for node in graph["nodes"]:
        name = node["name"]
        dependencies = node["dependencies"]
        require(name not in seen and set(dependencies)<=seen and len(set(dependencies))==len(dependencies),
                "dependency order "+name)
        expected = identity("loop-goal.v1",[scope,name,node["formula"],dependencies])
        same(node["id"],expected,"goal "+name)
        line = node["line"]
        require(type(line) is int and 1<=line<=len(code) and
                code[line-1].startswith("theorem "+name+" : "),"declaration "+name)
        seen.add(name)
    require(len(seen)==34 and graph["root"]=="checkedPerformance" and
            {"referenceOK","permutationOK","ledgerOK","firstOK","monotoneOK","workOK","capacityOK",
             "choicesOK","checkedLoop","pathCoverage","zeroOK","transferOK","checkedPerformance"}<=seen,
            "proof coverage")
    formulas = {n["name"]:n["formula"] for n in graph["nodes"]}
    require("∀ (n : Nat) (p : Vec)" in formulas["checkedLoop"] and
            "runFamily n p" in formulas["checkedLoop"] and
            "satisfiesRatio allOutputs 4 3" in formulas["checkedPerformance"],"family statement")
    names = re.findall(r"^run_cmd ORProof.audit "+chr(96)+r"([\w.]+)",source+appendix,re.M)
    require(len(names)==len(set(names)) and set(names)==set(proof["axioms"]) and
            seen|{"Witness.checkedFloor","classFloor","tightRatio","worstInput","objectiveLink"}<=set(names),
            "transitive audit inventory")
    require(all(type(deps) is list and set(deps)<={"propext","Quot.sound","Classical.choice"}
                for deps in proof["axioms"].values()),"unapproved axiom")
    require(proof["toolchain"].startswith("Lean (version 4.19.0,"),"frozen kernel")
    same([proof["trust"][k] for k in ("translation","proof","implementation_refinement","selector")],
         ["trusted","lean_kernel","open","all_allowed_actions"],"translation boundary")


def fraction(x):
    if type(x) is int:
        return Fraction(x)
    require(type(x) is dict and set(x)=={"rat"} and type(x["rat"]) is list and len(x["rat"])==2 and
            all(type(i) is int for i in x["rat"]) and x["rat"][1]>0,"exact coefficient")
    return Fraction(*x["rat"])


def reprice(linear,bindings):
    """Verify every affine combination over the rationals without invoking a proposer."""
    subject = linear["subject"]
    same([subject[k] for k in ("direction","violation","normalization","domain")],
         ["minimize","C - rho * B","undivided","Nat"],"analysis orientation")
    for k in ("program","task","reference"):
        same(subject[k],bindings[k],"linear binding "+k)
    certificate = linear["certificate"]
    require(set(certificate["bounds"])==set(BRANCHES) and not certificate["refinements"],"linear coverage")
    counts = []
    for name in BRANCHES:
        item = certificate["bounds"][name]
        branch,weights = item["branch"],item["multipliers"]
        same([branch["branch"],branch["orientation"],item["model"]],
             [name,"nonnegative",certificate["model"]],"affine scope")
        rows = branch["rows"]
        require(len(rows)==len(weights) and {r["name"] for r in rows}==set(weights),"multiplier coverage")
        sums = dict.fromkeys(("base","a","b","q","z"),Fraction(0))
        constant = Fraction(0)
        for row in rows:
            weight = fraction(weights[row["name"]])
            require(weight>=0 and row["origin"] and set(row["terms"])<=sums.keys(),"row origin or sign")
            constant += weight*fraction(row["constant"])
            for key,value in row["terms"].items():
                sums[key] += weight*fraction(value)
        goal = branch["goal"]
        require({k:v for k,v in sums.items() if v}=={k:fraction(v) for k,v in goal["terms"].items()}==
                {"base":4,"z":-3} and constant==fraction(goal["constant"])==0,"affine combination "+name)
        same(goal["origin"],dict(guarantee=0,task=bindings["task"],reference=bindings["reference"]),"goal origin")
        counts.append(len(rows))
    return counts


def verify_changes(linear,bindings):
    changed = linear["changes"]
    goals = changed["goals"]
    same([t["selector"] for t in goals],[None,"low","high",None,None],"fixed selectors")
    require(len({t["task"] for t in goals})==4 and goals[1]["task"]==goals[2]["task"]
            and goals[0]["task"]==bindings["task"],"analysis variation")
    kinds = ("initial","definedness","progress","termination","observation_permissions","budget",
             "membership","exit_coverage","feasibility","reference_validity","quality")
    ids = set()
    for row in goals:
        subject = identity("analysis-problem.v1",[row["task"],bindings["program"],row["selector"]])
        same(row["id"],subject,"analysis subject")
        same(row["goals"],[dict(kind=k,id=identity("analysis-goal.v1",[subject,k]),status="open")
                           for k in kinds],"goal binding")
        ids.update(g["id"] for g in row["goals"])
    same([changed[k] for k in ("region","reference")],[["E_SCOPE","/certificate/model"]]*2,"model reuse")
    same(changed["invalid_origin"],["E_ORIGIN","/rows/pair"],"unsupported refinement")
    return len(ids)


def verify_paths(paths):
    dist = "apply/distance/three_leg_shortcut@1"
    factory = "apply/factory/reserve_floor@1"
    direct = "apply/warehouse/direct_sum"
    west = "apply/warehouse/reserve_floor@1"
    def work(checked=(),blocked=(),reused=()):
        return dict(checked=sorted(checked),blocked=sorted(blocked),reused=sorted(reused))
    same(paths["initial"],["proved",work([factory,west,direct,dist])],"original proof paths")
    same(paths["revoked"],["incomplete",work(blocked=[factory,west],reused=[direct,dist]),"open",direct],
         "revocation")
    same(paths["restored"],["proved",work([factory,west],reused=[direct,dist])],"restoration")
    same(paths["changed"],[True,work([direct,west],reused=[factory,dist]),3],"same bound new inputs")
    same(paths["missing"],["open",work(blocked=[direct,west],reused=[factory,dist]),"regular_capacity"],
         "missing premise")


def assess(facts):
    p,g,five,paths,linear = (facts[k] for k in ("proof","graph","five","paths","linear"))
    graph_check(p,facts["program_sha256"])
    verify_paths(paths)
    count = verify_changes(linear,p["bindings"])
    sizes = reprice(linear,p["bindings"])
    same([a[0] for a in p["samples"]],list(JOBS),"edge inputs")
    for jobs,status,rows in p["samples"]:
        same([status,sorted(rows)],["instance_checked",schedules(jobs)],"allowed action coverage")
    same(p["worst"],dict(instance=p["bindings"]["instance"],actions="all",status="attained"),"witness")
    same(p["coverage"],["proved"]*5,"coverage and tightness")
    same(p["floor"],["all_feasible_decisions",8],"independent lower")
    same(g["audit"],dict(external=["forbidden_axiom",["untrusted"]],
                         placeholder=["forbidden_axiom",["sorryAx"]]),"axiom gate")
    omissions = ("permutationOK","ledgerOK","monotoneOK","firstOK","workOK","capacityOK")
    failures = {key:["E_COVERAGE","/graph/nodes"] for key in omissions}
    failures.update(dependencies=["E_CYCLE","/graph/nodes"],status=["E_UNKNOWN","/graph/nodes/0/status"],
                    formula=["E_EVIDENCE","/graph"],program=["E_EVIDENCE","/graph"])
    same(g["refusals"],failures,"graph rejection")
    stale = {k:["E_SCOPE","/certificate/upper/scope/"+k] for k in ("selector","reference","algorithm_class","program")}
    stale.update(path=["E_COVERAGE","/certificate/upper/scope/paths"],limit=["E_UNKNOWN","/evidence/attainment"])
    same(p["denials"],stale,"proof scope")
    same(linear["abstract"],[{"rat":[1,3]},False,"needs_concretization",False],"abstract counterexample")
    same(linear["witness"],[True,"open",True,{"n":3,"p":[1,1,2]},[0,1,0],{"rat":[1,3]}],"concrete witness")
    denied = {k:v[0] for k,v in linear["denials"].items()}
    same(denied,dict(multiplier="E_COMBINATION",orientation="E_ROW",normalization="E_ROW",origin="E_ROW",
                     empty="E_MISSING",threshold="E_SCOPE",witness="E_SCOPE"),"linear rejection")
    same(five["point"],{"m":[0,0,1,1,1]},"five job decision")
    same(five["substitution"],["E_EXIT","/exit/point"],"point substitution")
    rows = {}

    def record(key,reason,positive,negative,independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for label,(target,observed) in checks.items():
            same(observed,target,key+"/"+label)
        rows[key] = dict(reason=reason,checks=checks)

    ratio = {"rat":[4,3]}
    proof = ("kernel_tight_checked",p["status"])
    edges = ([1,8,4,2,2,2],[len(s[2]) for s in p["samples"]])
    theorem = (["kernel_export_checked","proved","proved","open","open","matched"],g["export"])
    replaced = (["export_mismatch",True,"open",True,"open"],g["replacement"])
    scope = (["E_SCOPE"]*3,[p["denials"][k][0] for k in ("reference","algorithm_class","selector")])
    optimum = (best_cost([3,3,2,2,2]),five["objective"])
    first = ([ratio,ratio],[p["upper"],p["lower"]])
    missing = (["E_COVERAGE"]*6,[g["refusals"][k][0] for k in omissions])
    equal,_,executions = p["samples"][2]
    reference = max(max(equal),(sum(equal)+1)//2)
    record("P3-01","逐项重建目标标识和依赖，拒绝循环、伪造结论和错误实例，注入超时后保持开放",
           proof,([failures["dependencies"],failures["status"],["E_SCOPE","/scope"]],
                  [g["refusals"]["dependencies"],g["refusals"]["status"],five["wrong"]]),
           (["unknown","backend_timeout","open"],g["timeout"]))
    record("P3-02","任意规模的非负整数工时，覆盖合法并列选择、空输入、零参照和阈值相等",
           proof,missing,edges)
    record("P3-03","保留抽象证明，拒绝替换的导出文件，解释器和二进制实现对应均开放",
           theorem,replaced,("open",p["trust"]["implementation_refinement"]))
    record("P3-04","撤销后选择独立路径，恢复和同界换输入分别重验，缺前提时阻止复用",
           ("proved",paths["restored"][0]),("open",paths["missing"][0]),([True,True],paths["cold"]))
    record("P3-05","同一程序合成上界和独立类下界，重查覆盖、支配、零分母和实际取等",
           first,scope,([best_cost(equal),3],[min(row[2] for row in executions),reference]))
    record("R08","核对带全称量词的实际程序定理和对应 Lean 声明清单",
           proof,missing,("all_allowed_actions",p["trust"]["selector"]))
    record("R09","关闭执行和枚举入口后重放五作业证书，跨实例和替换决策均失败",
           ([{"lower":a,"upper":b} for a,b in ((3,7),(6,7),(6,6))],five["bounds"]),
           (["E_SCOPE","/scope"],five["wrong"]),optimum)
    record("R10","导出文件变更不撤销原定理，未经核验的实现不能沿用对应结论",
           theorem,replaced,("open",p["trust"]["implementation_refinement"]))
    record("R22","改写程序、漏分支、未授权公理和占位证明均无法通过",
           proof,(["forbidden_axiom"]*2,[r[0] for r in g["audit"].values()]),missing)
    rows["R22"]["gap"] = "Lean 4 的公理与占位证明检查通过。候选尚未接入完整 Mathlib 依赖，翻译过程仍需信任宿主。"
    record("R38","按最小化方向重建违反量，选择器、参照、区域或输入域改变时拒绝旧绑定",
           (55,count),(["E_ENCODING","/body/1"],linear["changes"]["early"]),
           ("C - rho * B",linear["subject"]["violation"]))
    record("R39","未具体化的反例不淘汰程序，实际轨迹重放后确认违规，缺分支和无来源的约束被拒",
           ([True,"open",True],linear["witness"][:3]),(False,linear["abstract"][3]),
           ("E_COVERAGE",p["denials"]["path"][0]))
    record("R40","双机程序相对指定下界的紧性为 4/3，取等实例为三个等长作业",
           first,scope,({"rat":[best_cost([2,2,2]),3]},p["lower"]))
    record("R41","禁用提议器后核验六个分支的乘子，独立复算原方向的精确线性组合",
           (["kernel_transfer_checked",ratio,"open"],linear["result"]),
           (["E_COMBINATION","E_ROW","E_ROW"],[denied[k] for k in ("multiplier","orientation","normalization")]),
           ([3,3,8,7,8,8],sizes))
    return rows


if __name__=="__main__":
    criteria_review.main(sys.modules[__name__])
