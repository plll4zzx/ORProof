"""Compare fresh B14 compilation, execution and Lean conclusions with source allocations."""
from copy import deepcopy
from pathlib import Path
import sys

from . import criteria_review
from .acceptance import candidate, migration, oracle
from .acceptance.oracle import require
from .dispatch_review import plans
from .layer_review import same

ITEMS = ("R45",)
PROBE = Path(__file__).with_name("delivery_observations.py")
REVIEWER = "checks.delivery_review"
TRUST = ("限合成 B14 的共同可行性和两级目标错绑。信任 Python 执行器、输入解码、"
         "核验器与本机 Lean 环境。不声称业务最优、程序族精化或授权。")


def assess(facts):
    with candidate.checkout(migration.CLIENT_FIX) as root:
        spec, raw = oracle.inputs(root,"periods-bc")
    task = raw["instance"]
    old = oracle.read_bundle()["periods-bc"]
    compiled = [old["compiled"][k+"_ref"] for k in ("revision","task","program","subject")]
    executed = [old["execution"][k] for k in ("task","program","subject")]
    same(facts["compiled"],compiled,"original compilation")
    same(facts["executed"],executed,"program and execution")
    same(facts["original"],old["proof"]["original"]["axioms"],"original audited declarations")
    same(facts["projected"],old["execution"]["projection"],"projected evidence")
    base = {tuple(p):score for score,p in plans(task,"base",task["locked"])}
    values = []
    for point,score in facts["decisions"]:
        require(tuple(point) in base,"infeasible decision")
        same(score,base[tuple(point)],"two criteria")
        values.append(score)
    domains = {}
    for case in spec["transforms"][0]["scenarios"]:
        model = deepcopy(task)
        model["scenarios"]["base"]["capacity"] = case["capacity"]+[0,0]
        domains[case["name"]] = {tuple(p):v for v,p in plans(model,"base",task["locked"])}
    common = set.intersection(*(set(d) for d in domains.values()))
    require(len(common)==1,"unique common original solution")
    point, = common
    first = dict(zip(task["orders"],point[::len(task["buckets"])]))
    same(facts["point"],first,"actual exit")
    projection = facts["projected"]
    expected = [list(point),{k:len(v) for k,v in domains.items()},{k:v[point] for k,v in domains.items()}]
    checks = dict(positive=([compiled[0],compiled[1],first,"original_common_feasibility","proved","open","withheld"],
                            facts["checked"]),
                  negative=([["E_PARAMETER_MAP","/candidate/parameters/buckets"],["E_EVIDENCE","/execution"],
                             [["old","withheld",["stale_snapshot","infeasible_now"]],
                              ["weaker","withheld",["objective_mismatch"]],
                              ["expired","withheld",["expired_snapshot","missing_dispatch","missing_procurement"]]]],
                            [facts["mapping"],facts["swap"],facts["gates"]]),
                  independent=([expected,[[6,0],[6,2]]],
                               [[projection[k] for k in ("decision","individual","observed_scores")],values]))
    for k,(target,value) in checks.items():
        same(value,target,"R45/"+k)
    return dict(R45=dict(reason="冷重建共同可行性与原决策，分辨同费异策，拒绝错列、目标降级与过期输入",
                          checks=checks))


if __name__ == "__main__":
    criteria_review.main(sys.modules[__name__])
