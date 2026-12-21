"""Independently review the nine M1 cells and D04 on the frozen branch client."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import input_ledger
from .acceptance import candidate, decision, interfaces, migration, oracle, replay
from .acceptance.__main__ import evaluate
from .acceptance.oracle import require, identity
from .acceptance.replay import TASKS
from .input_review import encode

# Each row has its own observable, in addition to both sets of registered cases.
ROWS = {
    "L01": ("S01 S02", "四份向量证明的原文、单位和参照与 Lean 核对入口相符"),
    "L02": ("S07", "调度和背包使用相同的带类型索引结构，义务逐项可定位"),
    "L03": ("S06 S07 S08", "核对方向、参照和共同决策量词，改变参照后保证被反驳"),
    "L04": ("S10 S12 S13", "两次修订只改动获准的评分表达式或过程，任务和契约保持不变"),
    "L05": ("S01 S02 S03 S04 S05 S10", "重放绑定到原证明，拒绝错绑、漏项和越权升级"),
    "L06": ("S09", "从前提、结论和签名重建组件版本，核对实例实际引用的定理"),
    "L07": ("S11 S12 S15", "核对授权、撤销与恢复，定位修订后仍开放的义务"),
    "L08": ("S34 S35", "核对六份原输入、冷重放、反例和独立归档重建结果"),
    "L09": ("S06 S08", "逐条回查两组共同排程的原始情景、约束、条款和单位"),
    "D04": ("S10 S24", "交叉改名后索引一致，等值错绑和旧契约被拒，指定入口均可重放"),
}
REVIEWER = "checks.layer_review"
TRUST = ("限 M1 冻结案例与登记反例，信任宿主、输入解码、解释器和已登记的 Lean 工具链。"
         "不含算法族证明、业务发布、额外迁移或全量回归结论。")


def same(actual, expected, label):
    require(encode(actual) == encode(expected), label)
    return actual


def rebuild(base, sheet):
    """Reconstruct every supplied safety decision from pinned measurements."""
    def ref(key):
        artifact, = sheet["items"][key]["artifacts"]
        return base/artifact["file"], artifact["sha256"]

    empty = dict(sheet, items={k:dict(status="PENDING", reason="") for k in sheet["items"]})
    controls = [(key, *ref(key)) for key in sorted(sheet["items"])
                if key.startswith("S") and key not in {"S03","S09","S10","S13","S16","S35"}
                and sheet["items"][key]["status"] == "PASSED"]
    rebuilt = input_ledger.populate(empty, *ref("S13"), base, audit=ref("S35"),
                                    suite=controls, transfer=ref("S10"))
    same(sheet, rebuilt, "expected unmodified safety review")


def cross_names(root, rows):
    """Run each declaration under each of the other five real task filenames."""
    cases = [(task, alias) for task in TASKS for alias in TASKS if task != alias]
    commands = []
    with TemporaryDirectory() as tmp:
        for task, alias in cases:
            dest = Path(tmp)/task/(alias+".json")
            dest.parent.mkdir(exist_ok=True)
            dest.write_bytes((root/"examples/tasks"/(task+".json")).read_bytes())
            commands.append(["compile", str(dest)])
        results = interfaces._run(root, commands)
    require(len(cases) == len(results) == 30, "cross-name coverage")
    matrix = {}
    for (task, alias), (code, index) in zip(cases, results):
        same([code,index], [0,rows[task+"-index"]], task+" under "+alias)
        matrix.setdefault(task, {})[alias] = decision.digest(json.dumps(index,sort_keys=True).encode())
    return matrix


def library(root, rows):
    catalog = json.loads((root/"library/instance_lemmas.json").read_bytes())
    entries = {}
    for row in catalog["entries"]:
        ref = row["id"]+"@"+row["version"]
        atoms = row["premises"]+[row["conclusion"]]
        signatures = {a[0]:catalog["predicates"][a[0]] for a in atoms}
        require(ref not in entries and row["kind"]=="lemma" and row["premises"], "component contract")
        entries[ref] = dict(entry=ref, revision=identity("entry.v1",[row,signatures]),
                            theorem=row["theorem_ref"])
    refs = [[ref,obj["revision"]] for ref,obj in sorted(entries.items())]
    for task in TASKS:
        for index in (rows[task+"-index"], rows[task]["compiled"]):
            same(index["library_refs"],refs,task+"/component revisions")
    used = {"schedule":"ratio_of_lower@1","pack":"close@1","pack-swapped":"close@1"}
    for name, ref in used.items():
        same(rows[name]["proof"]["lemma"], entries[ref],name+"/theorem")
    require(rows["schedule-longest"]["proof"]["lemma"] is None,"refuted instance cited a lemma")
    return entries


def trace(root, rows, name, scenarios):
    _, raw = oracle.inputs(root,name)
    problem = raw["problem"]
    index = rows[name]["compiled"]
    origins = index["origin_map"]
    same([problem["quantifier"],problem["unit"],index["units"]["objective"]],
         ["fixed_all","piece","piece"],name+"/scope")
    same(index["units"]["decisions"],dict.fromkeys("HBC","piece"),name+"/units")
    same([s["name"] for s in problem["scenarios"]],list(scenarios),name+"/scenario order")
    links = []
    for i,scenario in enumerate(problem["scenarios"]):
        source = scenario["name"]
        same([r["rule"] for r in scenario["rows"]],
             ["capacity_first","capacity_second","deadline_0_1","lock_0_0"],name+"/rules")
        for j,rule in enumerate(scenario["rows"]):
            origin = origins["problem/constraints/"+str(len(links))]
            pointer = f"/scenarios/{i}/rows/{j}"
            clause = source+"/"+rule["rule"].split("_")[0]
            same([origin[k] for k in ("module","path","scenario","clause")],
                 ["problem",pointer,source,clause],name+pointer)
            links.append([pointer,clause])
        clauses = [origins[k]["clause"] for k in index["goal_refs"]
                   if origins[k].get("scenario")==source and "clause" in origins[k]]
        same(sorted(clauses),[source+"/"+r for r in
                              ("capacity","deadline","delivery","lock","objective","procurement")],
             name+"/clause coverage")
    return links


def revisions(rows):
    edits, pending = {}, {}
    for name,site in (("schedule","preference"),("pack","value_function")):
        old, report = rows[name+"-index"], rows[name]
        new = report["compiled"]
        step, = report["changes"]
        patch, = step["edits"]
        same([list(old["editable_nodes"]),patch["node"],step["task"],step["base"],new["parent"]],
             [[site],site,old["task_ref"],old["revision_ref"],old["revision_ref"]],name+"/edit")
        require(old["program_ref"]!=new["program_ref"] and all(old[k]==new[k] for k in
                ("task_ref","contract_ref","instance_ref","problem_ref","reference_ref")),name+"/identity")
        edits[name] = [site,old["program_ref"],new["program_ref"]]
        ids = [g["id"] for g in new["goals"] if g["status"]=="open"]
        same(ids,new["goal_refs"],name+"/open obligations")
        pending[name] = {key:new["origin_map"][key] for key in ids}
    return edits,pending


def observations(root, rows, report):
    titles = cross_names(root,rows)
    components = library(root,rows)
    edits, pending = revisions(rows)
    paths = {s:trace(root,rows,"periods-"+s.lower(),s) for s in ("AB","BC")}
    tasks = report["tasks"]
    sources, replayed, directions = {}, {}, {}
    for name in TASKS:
        initial, final = rows[name+"-index"],rows[name]["compiled"]
        spec, _ = oracle.inputs(root,name)
        proof = rows[name]["proof"]
        cold = rows[name+"-replay"]
        same(initial["source_refs"],spec["imports"],name+"/imports")
        same(cold["proof"],proof,name+"/proof")
        same([cold["status"],cold["digest"],cold["family"],tasks[name]["trust"]["publication"]],
             ["replayed",tasks[name]["digest"],"open","withheld"],name+"/replay")
        replayed[name] = cold["digest"]
        directions[name] = final["direction"]
        for entry in (initial,final):
            same([entry["schema"],entry["semantics"]],
                 ["orproof.compiled-revision.v1","orproof.math.v1"],name+"/schema")
            same([g["id"] for g in entry["goals"]],entry["goal_refs"],name+"/goal ids")
            require(len(set(entry["goal_refs"]))==len(entry["goal_refs"]) and
                    set(entry["goal_refs"])<=entry["origin_map"].keys(),name+"/origin coverage")
        if name in ("schedule","pack"):
            same(sorted(final),sorted(rows["schedule-index"]),name+"/IR fields")
        if name.startswith("periods-"):
            continue
        check = proof["source_check"]
        sources[name] = same(check["inputs"],{k:spec["imports"][k]["sha256"]
                                             for k in ("problem","instance","contract")},name+"/source")
        same([check[k] for k in ("syntax","semantics","optimum","reference","exit")],
             ["sourceIdentity","sourceMeaning","sourceOptimum","sourceReference","sourceExit"],name+"/Lean")
        same([check["units"]["consistency"],check["units"]["labels"],proof["reference"],proof["contract"]],
             ["sourceUnits","sourceUnitLabels",final["reference_ref"],final["contract_ref"]],name+"/claim")

    original = rows["schedule"]["history"][0]["prior_exit"]
    changed = rows["schedule-longest"]["proof"]
    same([original["point"],original["objective"]],[changed["point"],changed["objective"]],"fixed decision")
    require(original["contract"]!=changed["contract"] and original["reference"]!=changed["reference"]
            and original["id"]!=changed["id"],"contract substitution")
    denied = {k:[v["code"],v["path"]] for k,v in report["rejections"].items()}
    for key,v in report["rejections"].items():
        same([v["exit"],v["status"],v["writes"],v["external_calls"],*denied[key]],
             [1,"rejected",0,0,v["expected_code"],v["expected_path"]],key+"/rejection")
    same({name:sorted(set(v.values())) for name,v in titles.items()},
         {name:[report["aliases"][name]] for name in TASKS},"alias results")
    require(all(report["items"][k]["status"]=="PASSED" for k in ("D01","D02","D03")),"entry coverage")
    measured = {
        "L01": {name:tasks[name]["points"] for name in sources},
        "L02": [[len(rows[k]["compiled"]["goals"]),len(rows[k]["compiled"]["origin_map"])]
                for k in ("schedule","pack")],
        "L03": [directions,[tasks[k]["reference"] for k in TASKS[:4]]],
        "L04": [v[0] for v in edits.values()],
        "L05": [tasks[k]["status"] for k in TASKS],
        "L06": sorted(components),
        "L07": [report["agent"]["allowed"],report["agent"]["committed_events"],
                report["agent"]["recovered"],[len(v) for v in pending.values()]],
        "L08": [len(replayed),sum(t["points"] for t in tasks.values()),len(denied),len(report["scopes"])],
        "L09": [[len(paths[s]),tasks["periods-"+s.lower()]["common"]] for s in ("AB","BC")],
        "D04": [sum(map(len,titles.values())),original["status"],changed["status"],
                denied["wrong_contract"],denied["replaced"],len(report["legacy"])],
    }
    return dict(actual=measured, names=titles, sources=sources, components=components, edits=edits,
                pending=pending, paths=paths, replays=replayed, denied=denied, legacy=report["legacy"])


TARGETS = {
    "L01": {"schedule":8,"schedule-longest":8,"pack":32,"pack-swapped":32},
    "L02": [[46,54],[61,74]],
    "L03": [{k:("maximize" if k.startswith("pack") else "minimize") for k in TASKS},[2,15,1,15]],
    "L04": ["preference","value_function"],
    "L05": ["proved","proved","refuted","proved","proved","proved"],
    "L06": ["close@1","ratio_of_lower@1","ratio_of_upper@1"],
    "L07": [["preference"],["apply","undo","apply"],True,[46,61]],
    "L08": [6,2080,8,7],
    "L09": [[8,0],[8,1]],
    "D04": [30,"proved","refuted",["E_EVIDENCE","/compiled/task_ref"],["E_EVIDENCE","/report"],14],
}


def assess(report, checks):
    results = {}
    binding = report["binding"]
    require(binding["commit"]==migration.CLIENT_FIX and binding["task_runs"] and
            binding["version"]["baseline"]==migration.PINS[migration.CLIENT_FIX],"candidate")
    specs = list(report["criteria"]["layers"].items())
    require(len(specs)==9,"layer coverage")
    for key,(controls,reason) in ROWS.items():
        row = report["items"][key]
        require(row["status"]=="PENDING",key+"/already reviewed")
        evidence = {}
        for control in controls.split():
            data = report["items"][control]
            require(data["status"]=="PASSED",key+"/"+control)
            evidence[control] = data.get("artifacts") or data["independent_check"]["evidence"]
        actual = checks["actual"][key]
        same(actual,TARGETS[key],key+"/independent")
        pairs = {"independent":[TARGETS[key],actual]}
        if key=="D04":
            scope = "六份任务交叉改名、等值轨迹替换、契约替换与十四个旧入口"
            pairs["positive"] = [[6,14],[len(checks["replays"]),len(checks["legacy"])]]
            pairs["negative"] = [["E_EVIDENCE"]*2,[checks["denied"][k][0] for k in ("wrong_contract","replaced")]]
        else:
            title,spec = specs[int(key[1:])-1]
            same(row["title"],title,key+"/layer order")
            scope = spec["criterion"]
            pairs["frozen"] = [migration.PINS[migration.CLIENT_FIX],binding["version"]["baseline"]]
            for label in ("positive","negative"):
                names = spec[label]
                require(names and len(set(names))==len(names),key+"/"+label)
                pairs[label] = [dict.fromkeys(names,"passed"),{n:row["observed"][n] for n in names}]
        for label,(target,value) in pairs.items():
            same(value,target,key+"/"+label)
        results[key] = dict(scope=scope, reason=reason, controls=evidence, observations=pairs)
    return results


def ledger(sheet, results, record, pin):
    updated = deepcopy(sheet)
    for key,data in results.items():
        observations = {}
        for label,(target,actual) in data["observations"].items():
            observations[label] = dict(command="python -B -X utf8 -m checks.layer_review",
                                       input=key+"/"+label+" "+encode(data["controls"]),
                                       expected=encode(target),actual=encode(actual),artifact=pin)
        item = dict(status="PASSED",reviewer=REVIEWER,scope=data["scope"],reason=data["reason"],
                    trust=TRUST,artifacts=[dict(file=record.name,sha256=pin)],observations=observations)
        decision._check_item(record.parent.resolve(),key,
                             dict(kind="delivery" if key=="D04" else "layer",mandatory=True),item)
        updated["items"][key] = item
    return updated


def write(path, data):
    raw = (json.dumps(data,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf8")
    with path.open("xb") as out:
        out.write(raw)
    return decision.digest(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("client-repair","task-runs","review"):
        parser.add_argument("--"+flag,nargs=2,required=True)
    parser.add_argument("--regression",nargs=2)
    parser.add_argument("--audit-log",nargs=2)
    parser.add_argument("--runner-id")
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    path = Path(args.review[0]).resolve(strict=True)
    record = args.output.with_suffix(".observations.json")
    require(args.output.parent.resolve()==path.parent and not args.output.exists() and not record.exists(),
            "choose an unused output beside the partial ledger")
    # Re-run the acceptance entry point. A previously printed verdict is never an input.
    args.op, args.template = "inspect", False
    args.task_repair = args.repaired = args.rerun = None
    report = evaluate(args)
    sheet = decision._read(path,args.review[1])
    rebuild(path.parent,sheet)
    rows,pin = replay.transcript(Path(args.task_runs[0]),migration.CLIENT_FIX)
    same(pin,report["binding"]["task_runs"],"task transcript")
    with candidate.checkout(migration.CLIENT_FIX) as root:
        facts = observations(root,rows,report)
    results = assess(report,facts)
    record_pin = write(record,dict(schema="orproof.m1-layer-review.v1",binding=report["binding"],
                                   reviewer=REVIEWER,source=decision.digest(Path(__file__).read_bytes()),
                                   safety_review=args.review[1],trust=TRUST,results=results,checks=facts,
                                   criteria=report["criteria"]["layers"],acceptance="open"))
    partial = ledger(sheet,results,record,record_pin)
    print(encode(dict(populated=sorted(results),observations_sha256=record_pin,
                      partial_sha256=write(args.output,partial),acceptance="open")))


if __name__=="__main__":
    main()
