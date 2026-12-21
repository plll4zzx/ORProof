"""Verify the two historical extension windows and the frozen candidate's actual dependency graph."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from . import criteria_review
from .acceptance import migration
from .acceptance.oracle import identity, require
from .layer_review import same

ITEMS = ("R19", "Q05", "R31")
PROBE = Path(__file__).with_name("library_observations.py")
REVIEWER = "checks.library_review"
TRUST = ("仅核对两次核心冻结各自之后的覆盖扩展、已登记的库和合成依赖图。"
         "两轮之间有单独的核心变更。信任程序翻译与 Lean 工具链，不授予未见题或实现细化结论。")
FIRST = "f2d17c97ad57f47423f1e4fe837fdee17b1dd051"
COVER = "90c275d8f8cdc6e575c14617cb58d4b17d1788e4"
SECOND = "daa48db07fb11406bf0d86fa2a4dcca7b44f7b5b"
LINK = "409615b06ce103bc23ff488dc760f7d5b7348ca6"
CLIENT = migration.CLIENT_FIX


def git(*args):
    return subprocess.check_output(["git","--no-replace-objects",*args],cwd=PROBE.parents[1])


def inventory():
    changes = []
    for base, child in ((FIRST,COVER),(SECOND,LINK)):
        same(git("rev-parse",child+"^").decode().strip(),base,"extension parent")
        changes.append(git("diff","--no-renames","--name-only",base,child).decode().splitlines())
    docs = ["ORProof.md","docs/development-status.md","docs/p7.md"]
    tests = ["tests/p7/unweighted.py","tests/test_p7_unweighted.py"]
    model = ["examples/p7/cover/"+s for s in ("exact.orp","matching.orp","model.json","offline.json","path.json","twice.json")]
    first = model+["library/p7/Matching.lean"]
    second = ["examples/p7/cover/scores.json","library/p7/Link.lean","tests/p7/preferences.py"]
    same(changes,[sorted(docs+tests+extra) for extra in (first,second)],"unregistered extension change")
    git("merge-base","--is-ancestor",COVER,SECOND)
    git("merge-base","--is-ancestor",LINK,CLIENT)
    require(not git("diff","--name-only",COVER,CLIENT,"--",*first),"original extension drift")
    require(not git("diff","--name-only",LINK,CLIENT,"--",*second,tests[1]),"link or tests drift")
    require(not git("diff","--name-only",FIRST,CLIENT,"--","tests/cover_oracle.py"),"reference drift")
    pins = [json.loads(git("show",ref+":checks/p7.lock.json"))["id"] for ref in (FIRST,SECOND,CLIENT)]
    harness = git("show",LINK+":"+tests[0])
    require(harness.count(pins[1].encode())==1 and
            harness.replace(pins[1].encode(),pins[2].encode())==git("show",CLIENT+":"+tests[0]),"test harness drift")
    return pins


def dependencies():
    spec = json.loads(git("show",CLIENT+":library/catalog.json"))
    dag = {}
    for entry in spec["entries"]:
        ref = entry["id"]+"@"+entry["version"]
        signatures = {a[0]:spec["predicates"][a[0]] for a in entry["premises"]+[entry["conclusion"]]}
        dag[ref] = dict(kind="entry",revision=identity("entry.v1",[entry,signatures]),
                        requires=sorted(entry["dependencies"]))
    lemma = "reserve_floor@1"
    for name,kind,revision,deps in (("left","proof","a",[lemma]),("right","proof","b",[lemma]),
                                   ("joined","instance","both",["left","right"]),
                                   ("second","instance","one",["right"]),
                                   ("independent","instance","other",["residual_flow@1"])):
        dag[name] = dict(kind=kind,revision=revision,requires=deps)
    lost = {lemma}
    while True:
        new = {n for n,v in dag.items() if lost.intersection(v["requires"])}-lost
        if not new:
            break
        lost.update(new)
    instances = {n for n,v in dag.items() if v["kind"]=="instance"}
    return dag, dict(invalidated=sorted(instances & lost),retained=sorted(instances-lost),
                     causes={name:[lemma] for name in lost})


def assess(facts):
    pins = inventory()
    dag, impact = dependencies()
    same(facts["dependency"],dag,"versioned graph")
    data = json.loads(git("show",CLIENT+":examples/p7/cover/path.json"))
    same(facts["sample"],data,"cover instance")
    edges = list(zip(data["left"],data["right"]))
    feasible = [list(x) for x in product((0,1),repeat=data["n"]) if all(x[u] or x[v] for u,v in edges)]
    optimum = min(map(sum,feasible))
    for status,point,cost in facts["executions"]:
        same(status,"execution_checked","actual run")
        require(point in feasible,"uncovered edge")
        same(cost,sum(point),"charge")
    exact,approx = [x[2] for x in facts["executions"]]
    audits = facts["proof"][3]
    same(sorted(audits),sorted("vectorData vectorInit vectorSafe vectorEnabled vectorPreserve vectorDecrease vectorExit checkedVector".split()),"proof inventory")
    require(all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in audits.values()),"dependency")
    rows = {}

    def record(key,reason,positive,negative,independent):
        checks = dict(positive=positive,negative=negative,independent=independent)
        for label,(expected,value) in checks.items():
            same(value,expected,key+"/"+label)
        rows[key] = dict(reason=reason,checks=checks)

    model = "50ce1f447b12aebb949051c5210894a7ba5684e33cbf118961f9b0f72b827b20"
    record("R19","精确与匹配程序共用覆盖模型，改写端点更新后旧证明被拒，重新核验仍开放",
           ([[model]*3,["proved",True,"open"]],[facts["model"],facts["proof"][:3]]),
           (["E_EVIDENCE","open"],facts["refused"]),([optimum,True],[exact,optimum<=approx<=2*optimum]))
    record("Q05","逐次对照两个冻结窗口，核对覆盖扩展、测试与依赖版本，保留中间核心变更",
           ([migration.PINS[CLIENT],"unchanged",{},{},[]],facts["freeze"]),("E_UNKNOWN",facts["forged"]),
           (["e989361bf9e0b8742677028e7e21cf055b511342fc535db4c875935931509af7",
             "a8414b541931337c08df3a3c7cfd84ad3e7a200a941a927a08adb37c697ac3b2",migration.PINS[CLIENT]],pins))
    record("R31","经验条目只作建议，撤销引理后沿全部依赖边核对受影响实例与独立候选",
           ({"aggregate_capacity@1":"proposal_only","historical_routes@1":"suggestion_only",
             "reserve_floor@1":"requires_replay"},facts["entries"]),("E_REPLAY",facts["denied"]),
           ([impact,True],[facts["lost"],facts["unchanged"]]))
    return rows


if __name__ == "__main__":
    criteria_review.main(sys.modules[__name__])
