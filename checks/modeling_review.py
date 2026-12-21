"""Review modeling requirements and work packages against bcee359."""
import argparse
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from . import criteria_tests
from .acceptance import candidate, decision, migration
from .acceptance.__main__ import evaluate
from .acceptance.oracle import require
from .input_review import encode
from .layer_review import same, write

HERE = Path(__file__).resolve()
PROBE = HERE.with_name("model_observations.py")
LEAN = HERE.with_name("Nonattainment.lean")
TRUST = ("M1 有限实例和登记反例，信任输入解码、运行宿主与冻结 Lean 内核。"
         "下确界案例是复核端对候选正式语义的实例化。保留各项已知限制。")
DOMAIN_GAP = "已测空归约和非法索引、除零的求值诊断，尚缺这些表达式在所有可达分支上的定义域义务核验。"


def source():
    return {p.name:decision.digest(p.read_bytes().replace(b"\r\n",b"\n")) for p in (HERE,PROBE,LEAN)}


def differential(report):
    """Reconstruct decisions independently of the candidate, adapter and legacy evaluators."""
    cases = (
        ("three_jobs.json",dict(n=3,p=[2,2,2])),
        ("five_jobs.json",dict(n=5,p=[3,3,2,2,2])),
        ("items.json",dict(n=5,capacity=10,w=[2,3,4,5,9],v=[3,4,5,8,10])),
        ("empty",dict(n=0,w=[],v=[],capacity=1)),
        ("zero-capacity",dict(n=2,w=[1,2],v=[5,7],capacity=0)),
        ("zero-weight",dict(n=3,w=[0,0,2],v=[5,-1,8],capacity=0)),
    )
    same([report["semantics"],report["failed"],len(report["cases"])],["orproof.math.v1",0,6],"baseline")
    scores = []
    for i,(case,(name,data)) in enumerate(zip(report["cases"],cases)):
        shared = i<3
        same([case["source"],case["data"],bool(case["legacy"]),len(case["rows"])],
             [name,data,shared,2**data["n"]],name+"/input")
        costs = []
        for bits,row in zip(product((0,1),repeat=data["n"]),case["rows"]):
            chosen = [j for j,bit in enumerate(bits) if bit]
            if "p" in data:
                lhs = sum(data["p"][j] for j in chosen)
                value = max(lhs,sum(data["p"])-lhs)
                expected = dict(direction="minimize",feasible=True,constraints=[],objective=value)
                var = "m"
            else:
                feasible = sum(data["w"][j] for j in chosen)<=data["capacity"]
                value = sum(data["v"][j] for j in chosen)
                expected = dict(direction="maximize",feasible=feasible,constraints=[feasible],objective=value)
                var = "x"
            same(row,dict(point={var:list(bits)},actual=expected,expected=expected,
                          independent=expected,adapter=expected if shared else None,diagnostic=None),
                 name+"/"+str(bits))
            if expected["feasible"]:
                costs.append(value)
        scores.append([len(case["rows"]),(min if i<2 else max)(costs)])
    invalid = report["invalid"]
    same(len(invalid),3,"invalid coverage")
    diagnostics = []
    for entry,(data,point,code,path) in zip(invalid,(
            (dict(n=3,p=[2,2]),None,"E_SHAPE","/data/p"),
            (dict(n=1,p=[True]),None,"E_TYPE","/data/p/0"),
            (dict(n=1,p=[2]),dict(m=[2]),"E_DOMAIN","/point/m/0"))):
        actual = entry["actual"]
        same([entry["data"],entry["point"],entry["matched"],entry["expected"],actual["code"],actual["path"]],
             [data,point,True,dict(code=code,path=path),code,path],"negative baseline")
        diagnostics.append([actual["code"],actual["path"]])
    return scores,diagnostics


def assess(facts):
    t,h,a,s = (facts[k] for k in ("terms","contracts","allocation","structures"))
    scores,diagnostics = differential(facts["baseline"])
    exits = [row["exit_code"] for row in facts["legacy"]]
    same([len(exits),exits.count(0),exits.count(1)],[14,10,4],"compatibility")
    same([t["empty"],t["index"],t["zero"]],[[0,7],["E_INDEX","/term/2"],["E_ZERO","/term/2"]],"term diagnostics")
    same(s["axioms"],dict(chainOrder=["Quot.sound","propext"],chainInfimum=[],
                          chainFeasibleUnattained=["propext"],chainInfeasible=["Quot.sound","propext"]),"audits")
    require(s["version"].startswith("Lean (version 4.19.0,"),"toolchain")
    link = "docs/legacy/p5/production-case.md#Table 1-1-1"
    links = {name:{f"BR{i:02}":[link,"relaxed" if i==3 and name=="no_deadline" else "encoded"]
                   for i in range(1,7)} for name in ("flow","allocation","no_deadline")}
    same(a["links"],links,"rule coverage")
    split = ["div 7","mod 7 after normalization"]
    forms = dict(allocation=["exact",["cost","changed"]],flow=["exact",split],no_deadline=["relaxation",split])
    same(a["forms"],forms,"secondary objective")
    same([t["alpha"],t["independent"]],[[True,True,8,8,0],21],"alpha and substitution")
    same(h["references"],[["3","3","4"],["5/2","4","4"]],"floor and optimum")
    same(h["preconditions"],["proved","refuted",True],"preconditions")
    host = [["/body/1/2/0","/body/6"],True,"counterexample"]
    same(h["programs"],[True,host,host],"postcondition deletion")
    same(s["triangle"],[2,"instantiated",False,"refuted_law"],"triangle")
    same(s["false_optimum"],["open",True],"nonattainment counterexample")
    same(a["reverse"],{"historical_routes@1":"suggestion_only","reserve_floor@1":"requires_replay",
                       "aggregate_capacity@1":"proposal_only"},"authority")
    same(h["class_check"],["violated","decision_only",{"rat":[1,1]},"open"],"class bound")
    same(facts["limits"],{k:["open","not_compiled"] for k in ("quadratic","expected")},"scope")
    front = [[{"rat":[i,1]},{"rat":[1-i,1]}] for i in (0,1)]
    front.insert(1,[{"rat":[1,2]},{"rat":[1,2]}])
    same(s["pareto"],front,"efficient choices")
    rows = {}

    def record(key, reason, positive, negative, independent):
        pairs = dict(positive=positive,negative=negative,independent=independent)
        for label,(target,observed) in pairs.items():
            same(observed,target,key+"/"+label)
        rows[key] = dict(reason=reason,observations=pairs)

    legacy = (["E_LEGACY_UNSUPPORTED","/legacy/2"],t["legacy"])
    denials = (["E_SCOPE","E_GOAL","E_DATA","E_GOAL"],[r["error_code"] for r in facts["legacy"] if r["exit_code"]])
    shape = (["E_SHAPE","/data/p"],t["shape"])
    models = ([True,True,True,7,10,"sum"],t["models"])
    totals = ([[8,4],[32,6],[32,15],[1,0],[4,0],[8,5]],scores)
    missing = (["E_MISSING_LAW","/uses/0/law"],s["missing"])
    record("P1-01","十个旧版正例和四个拒绝结果按原始输出重放",(10,exits.count(0)),denials,legacy)
    record("P1-02","改名保留语义，遮蔽改变绑定，拒绝捕获、浮点与重复字段",
           ([True,True,8,8,0],t["alpha"]),
           ([["E_CAPTURE","/term/3"],["E_EXACT","/v/0"],["E_DUPLICATE","/v/x"]],
            [t["capture"],t["number"],t["duplicate"]]),(21,t["independent"]))
    record("P1-03","同一符号求和绑定不同规模，变更外部输入不改写声明",models,shape,totals)
    record("P1-04","新旧模型共有的七十二个决策逐项比较方向、可行性与费用",
           (72,sum(v[0] for v in scores[:3])),legacy,totals)
    record("P1-05","区分相对下界与最优值，一项过强前提在宿主输入上被反驳",
           ("proved",h["preconditions"][0]),(["refuted",True],h["preconditions"][1:]),
           (["3","3","4"],h["references"][0]))
    record("P1-06","完整枚举八十五个决策，三种无效输入均有错误类别和路径",totals,
           ([["E_SHAPE","/data/p"],["E_TYPE","/data/p/0"],["E_DOMAIN","/point/m/0"]],diagnostics),
           (85,sum(v[0] for v in scores)))
    record("P1-07","结构定理需要性质，存在性不能执行，Lean 核对可行但下确界未取得的例子",
           (["instantiated",False],s["triangle"][1:3]),missing,("accepted",s["order"]))
    record("P1-08","两个精确表示和一个松弛保留次目标及六条来源，松弛解违反交期",
           ([1,3],[a["roots"],len(a["forms"])]),(["E_TRANSFER","/goal"],a["transfer"]),
           ([[10,2],"unknown",["BR03"]],a["loss"]))
    record("P1-09","正向检索网络算法，反向检索容量引理，建议项不能签发结论",
           ([["residual_flow@1","requires_replay"]],a["forward"]),([],a["wrong"]),
           ([[14,2],["kernel_checked",1,True]],[a["solved"],a["kernel"]]))
    record("P1-10","同值参照保留不同身份，单个决策的坏例不能冒充全类下界",
           ([3,3],h["identities"]),(["E_MISSING","/evidence/schema"],h["class_error"]),
           (["5/2","4","4"],h["references"][1]))
    record("R01","检查不同实例身份和不可变绑定，拒绝维度不符",models,shape,totals)
    record("R03","清空子过程后置条件后，两个出口仍执行宿主契约检查",
           (host,h["programs"][1]),(["refuted",True],h["preconditions"][1:]),(host,h["programs"][2]))
    record("R04","原方向下检查零基准、负值、邻域及逐例不劣，拒绝以总和改善替代逐例比较",
           (["exit_checked","exit_checked"],[h["zero"],h["additive"]]),
           (["blocked",["refuted","refuted","exit_checked"]],[h["negative"],h["individual"]]),
           (["proved","refuted"],h["local"]))
    record("R20","保留旧版命令和拒绝语义，不支持的模型迁移显式失败",totals,legacy,denials)
    record("R21","移除三角不等式后距离函数可执行，依赖该性质的定理无法实例化",
           (2,s["triangle"][0]),missing,("refuted_law",s["triangle"][-1]))
    record("R25","分别检查不可行与未取得、有效点与支配关系，收敛和概率证明保持开放",
           ("accepted",s["order"]),(["E_DOMINATED","/candidate/policies/0"],s["dominated"]),(front,s["pareto"]))
    return rows


def verify(record, report):
    registry = {**report["criteria"]["packages"],**report["criteria"]["requirements"]}
    same(record["binding"],report["binding"],"review binding")
    same(record["source"],source(),"review source")
    same(record["prior"],report["review_sha256"],"prior review")
    require(record["schema"]=="orproof.modeling-review.v1" and record["acceptance"]=="open","review scope")
    raw = (json.dumps(record["registered"],sort_keys=True,indent=2)+"\n").encode()
    same(record["tests_sha256"],decision.digest(raw),"registered test digest")
    same(record["pending"],{"R02":DOMAIN_GAP},"unverified domain obligations")
    criteria_tests.verify(record["registered"],report["binding"],registry,criteria_tests.MODELING)
    same(record["facts"]["legacy"],report["legacy"],"legacy behavior")
    same(record["facts"]["limits"],limits(report),"scope limits")
    results = assess(record["facts"])
    require(set(results)==set(criteria_tests.MODELING)-{"R02"},"review coverage")
    same(record["results"],results,"review decisions")
    return results


def limits(report):
    return {name:[report["scopes"][name][key] for key in ("formal","program")]
            for name in ("expected","quadratic")}


def populate(sheet, report, artifact, pin):
    record = decision._read(artifact,pin)
    results = verify(record,report)
    same(sheet["binding"],report["binding"],"input sheet")
    updated = deepcopy(sheet)
    for key in criteria_tests.MODELING:
        row = report["items"][key]
        same(sheet["items"][key],dict(status="PENDING",reason=""),key+"/existing record")
        require(row["status"]=="PENDING",key+"/existing result")
        if key=="R02":
            updated["items"][key]["reason"] = DOMAIN_GAP
            continue
        spec = report["criteria"]["packages" if key.startswith("P") else "requirements"][key]
        scope = spec["criterion"].split("|")[-2].strip() if key.startswith("P") else spec["source"]["requirement"][1]
        group = record["registered"]["groups"][key]
        observations = {**results[key]["observations"],
                        "registered":[dict.fromkeys(group,"passed"),
                                      {k:record["registered"]["result"]["tests"][k] for k in group}]}
        entry = dict(status="PASSED",scope=scope,reviewer="checks.modeling_review",
                     reason=results[key]["reason"],trust=TRUST+spec.get("limit",""),
                     artifacts=[dict(file=artifact.name,sha256=pin)],observations={
                         label:dict(command="python -B -X utf8 -m checks.modeling_review",
                                    input=key+"/"+label+" "+record["tests_sha256"],
                                    expected=encode(expected),actual=encode(actual),artifact=pin)
                         for label,(expected,actual) in observations.items()})
        decision._check_item(artifact.parent.resolve(),key,row,entry)
        updated["items"][key] = entry
    return updated


def collect(report, tests):
    path,anchor = tests
    registered = decision._read(Path(path),anchor)
    registry = {**report["criteria"]["packages"],**report["criteria"]["requirements"]}
    criteria_tests.verify(registered,report["binding"],registry,criteria_tests.MODELING)
    with candidate.checkout(migration.CLIENT_FIX) as root:
        child = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(PROBE),str(LEAN)],
                               cwd=root,capture_output=True,timeout=1200)
        if child.returncode or child.stderr:
            raise ValueError("model observations failed "+child.stderr.decode("utf8","replace")[-500:])
    facts = json.loads(child.stdout,object_pairs_hook=decision._unique)
    facts.update(legacy=report["legacy"],limits=limits(report))
    return dict(schema="orproof.modeling-review.v1",binding=report["binding"],prior=report["review_sha256"],
                source=source(),registered=registered,tests_sha256=anchor,facts=facts,
                results=assess(facts),pending={"R02":DOMAIN_GAP},acceptance="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("client-repair","task-runs","review","tests"):
        parser.add_argument("--"+flag,nargs=2,required=True)
    parser.add_argument("--regression",nargs=2)
    parser.add_argument("--audit-log",nargs=2)
    parser.add_argument("--runner-id")
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    path = Path(args.review[0]).resolve(strict=True)
    artifact = args.output.with_suffix(".observations.json")
    require(args.output.parent.resolve()==path.parent and not args.output.exists() and not artifact.exists(),
            "choose an unused output beside the partial ledger")
    args.op,args.template = "inspect",False
    args.task_repair = args.repaired = args.rerun = None
    report = evaluate(args)
    sheet = decision._read(path,args.review[1])
    record = collect(report,args.tests)
    pin = write(artifact,record)
    updated = populate(sheet,report,artifact,pin)
    print(encode(dict(populated=sorted(record["results"]),observations_sha256=pin,
                      partial_sha256=write(args.output,updated),acceptance="open")))


if __name__=="__main__":
    main()
