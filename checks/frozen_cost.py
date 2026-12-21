"""Supplement Q04 on the registered frozen tree, retaining incomplete measurements."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

from . import (bound_review as bound, cost_review, criteria_review,
               frozen_terms, protocol_review)
from .acceptance import candidate, decision, migration, oracle, replay
from .acceptance.oracle import identity, require
from .input_review import encode
from .layer_review import same, write

PROBE = Path(__file__).with_name("frozen_cost_probe.py")
PRIOR = "5dd79aaf2f8898a0b1a509b83a8ed7fb640b2ed114ebb2fb267b501403945273"
TERMS = "8e40512d4250d83d4e9075d23c92f829ecda66d77a889724e8bf1141f359d70a"
PROTOCOL = "33203f695ee297cb8e3cb62241dd4d647addfe1f86e10c7eb80f7493468d220b"
TASKS = ("schedule","pack","schedule-longest")
MODES = ("incremental","cold")
INCOMPLETE = "999656b211fe008addb3fcb0c2134e5ce16c7503079de898871e718d9fffc9eb"
INCOMPLETE_PROBE = "1463ffe18204eb03b4cba2d9352e1443b6753239b12de09c9b4705dbf838ada1"


def sources():
    return {p.name:decision.digest(p.read_bytes().replace(b"\r\n",b"\n"))
            for p in (PROBE,Path(__file__),Path(cost_review.__file__))}


def capture():
    attempts = {}
    for name in TASKS:
        attempts[name] = {}
        for mode in MODES:
            with candidate.checkout(migration.CLIENT_FIX) as root:
                proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(PROBE),name,mode],
                                      cwd=root,capture_output=True,timeout=300)
                require(not proc.returncode and not proc.stderr,"measurement "+name+"/"+mode)
                attempts[name][mode] = json.loads(proc.stdout,object_pairs_hook=decision._unique)
    return attempts


def summarize(row,idx,work,name,*,missing=False):
    same([row[k] for k in ("task","revision","program")],
         [idx[k+"_ref"] for k in ("task","revision","program")],"revision binding")
    for key in ("cold","revision","reused","rechecked"):
        same(row[key],work[key],"archived work "+key)
    require(len(row["goals"])==len(set(row["goals"])) and
            Counter(row["goals"])==Counter(work["rechecked"]+work["reused"]),"goal partition")
    same(row["pending"],0,"unproved local goals")
    variable,size = ("x",5) if name=="pack" else ("m",3)
    visits = {k:[{v:tuple(bits) for v,bits in p.items()} for p in points] for k,points in row["visits"].items()}
    passes = cost_review.coverage(visits,variable,size)
    commands,modules = cost_review.command_counts([tuple(c) for c in row["commands"]])
    same(row["calls"],dict(passes,lake=commands,audited_module=modules),"call coverage")
    cached = name=="pack" and bool(row["reused"])
    same([commands,modules],[3,1] if cached else [5,2],"Lean launches")
    same(row["solver_calls"],0,"unregistered solver")
    same(row["phases"],dict.fromkeys("preprocess train query compute postprocess verify".split(),0),"charges")
    scans = row["scans"]
    valid = [s for s in scans if len(s)==5]
    if missing:
        require(scans and not valid and all(len(s)==2 for s in scans),"expected missing scans")
        times = [row[k] for k in ("compile_ns","execute_ns","verify_ns")]
        require(all(type(t) is int and t>0 for t in times) and sum(times)==row["wall_ns"],"wall time")
        return dict(missed=len(scans),peak_bytes=None,wall_ns=row["wall_ns"],rechecked=len(row["rechecked"]))
    require(valid and len(scans)<=24000,"missing samples")
    memory = dict(scans=scans,window_ns=row["window_ns"],truncated=False,
                  samples=len(valid),missed=len(scans)-len(valid),lean_samples=sum(s[4]>0 for s in valid),
                  sampled_rss_bytes=max(s[2]+s[3] for s in valid),host_rss_bytes=max(s[2] for s in valid),
                  descendants_rss_bytes=max(s[3] for s in valid) or None,lean_rss_bytes=max(s[4] for s in valid) or None)
    measured = cost_review.reduce_scans(dict(row,memory=memory,counts=dict(lake_commands=commands)))
    return dict(measured,wall_ns=row["wall_ns"],goals=len(row["goals"]),rechecked=len(row["rechecked"]),
                declarations=len(row["declarations"]),lake=commands,modules=modules,
                finite_optimization_calls=len(passes)-1,proof_enumerations=1,solver_calls=row["solver_calls"])


def assess(attempts,root,*,missing=False):
    archive,pin = replay.transcript(bound.BASE/"tasks.zip",migration.CLIENT_FIX)
    same(pin,bound.TASKS,"task archive")
    require(set(attempts)==set(TASKS),"task inventory")
    results = {}
    environments = set()
    for name in TASKS:
        task = archive[name]
        spec,src = oracle.inputs(root,name)
        oracle.linkage(root,archive,name,spec)
        oracle.vectors(spec,src,task,name)
        require(set(attempts[name])==set(MODES),"missing mode")
        results[name] = {}
        for mode in MODES:
            attempt = attempts[name][mode]
            environments.add(tuple(attempt[k] for k in ("platform","python","psutil")))
            same([attempt["name"],attempt["request"]],[name,identity("cost-input",[spec,task["changes"]])],"input")
            work = archive[name+("-run" if mode=="incremental" else "-replay")]["local_work"]
            rows = attempt["rows"]
            same(len(rows),len(work),"revision count")
            results[name][mode] = []
            for i,row in enumerate(rows):
                idx = task["compiled"] if i else archive[name+"-index"]
                summary = summarize(row,idx,work[i],name,missing=missing)
                same(row["declarations"],sorted(task["proof"]["axioms"]),"declarations")
                expected = {k:task["proof"][k] for k in ("point","objective","status","checked_points")}
                if not i and name=="schedule":
                    expected["point"] = {"m":[0,1,0]}
                same(row["conclusion"],expected,"guarantee")
                require(row["toolchain"].startswith("Lean (version 4.19.0,") and
                        all(len(bytes.fromhex(row[k]))==32 for k in ("execution","proof")),"identity")
                other = attempts[name]["incremental"]["rows"][i]
                for key in ("execution","proof","toolchain","conclusion","goals"):
                    same(row[key],other[key],key+" divergence")
                results[name][mode].append(summary)
    require(len(environments)==1 and all(next(iter(environments))),"runtime mismatch")
    return results


def replay_terms(root):
    report = frozen_terms.replay_host(root)
    path = root/"terms.json"
    raw = (bound.BASE/"close-06/terms.json").read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),TERMS,"term record")
    with path.open("xb") as out:
        out.write(raw)
    return frozen_terms.extend(root,report,path,TERMS)


def populate(root,report,path,pin):
    same(report["review_sha256"],PRIOR,"prior review")
    sheet = decision._read(root/"full-terms.json",PRIOR)
    same(sheet["binding"],report["binding"],"candidate")
    record = decision._read(root/"full-protocol.observations.json",PROTOCOL)
    original = criteria_review.verify(protocol_review,record,dict(report,review_sha256=record["prior"]))["Q04"]
    same(sheet["items"]["Q04"],dict(status="PENDING",reason=original["gap"]),"prior gap")
    rule = report["items"]["Q04"]
    same(rule["status"],"PENDING","existing decision")
    same(rule["observed"],dict.fromkeys(record["registered"]["groups"]["Q04"],"passed"),"registered cases")
    evidence = decision._read(path,pin)
    if pin==INCOMPLETE:
        same([evidence[k] for k in ("commit","probe","archive","status","prior")],
             [migration.CLIENT_FIX,INCOMPLETE_PROBE,bound.TASKS,"missing_samples",
              "fde16b784c054ba637eadfe6b18f1e2a24c00817755502fbef11e2c53740d1ba"],"retained attempt")
        with candidate.checkout(migration.CLIENT_FIX) as tree:
            results = assess(evidence["attempts"],tree,missing=True)
        missed = sum(r["missed"] for case in results.values() for rows in case.values() for r in rows)
        same(missed,1559,"incomplete sample count")
        sheet["items"]["Q04"]["reason"] = (
            "五对执行和证明一致，已核对目标、求解调用与时间。1559 次进程采样均无读数，合计峰值待测。"
            "缺测记录 SHA256 "+pin)
        return sheet
    same([evidence[k] for k in ("commit","source","prior","archive")],
         [migration.CLIENT_FIX,sources(),PRIOR,bound.TASKS],"measurement binding")
    with candidate.checkout(migration.CLIENT_FIX) as tree:
        results = assess(evidence["attempts"],tree)
    same(evidence["summary"],results,"reported resources")
    checks = dict(positive=([1,2],[results[n]["incremental"][1]["rechecked"] for n in TASKS[:2]]),
                  negative=(["refuted"]*2,[evidence["attempts"][TASKS[2]][m]["rows"][0]["conclusion"]["status"]
                                            for m in MODES]),
                  independent=([15,26],[results[n]["cold"][1]["rechecked"] for n in TASKS[:2]]))
    item = dict(status="PASSED",reviewer="checks.frozen_cost",
                reason="按原修订核对局部目标、求解调用、耗时与宿主加后代采样峰值。五对执行和证明一致，包括反例",
                scope=report["criteria"]["requirements"]["Q04"]["source"]["requirement"][1],
                trust="限冻结版调度和背包编辑及调度反例。信任本地采样和单调时钟。RSS 可能漏掉短峰或重复统计共享页。",
                artifacts=[dict(file=path.name,sha256=pin),dict(file="full-protocol.observations.json",sha256=PROTOCOL)],
                observations={k:dict(command="python -B -m checks.frozen_cost --capture",input=bound.TASKS,
                                     expected=encode(a),actual=encode(b),artifact=pin) for k,(a,b) in checks.items()})
    decision._check_item(root.resolve(),"Q04",rule,item)
    sheet["items"]["Q04"] = item
    return sheet


def extend(root,report,path,pin):
    sheet = populate(root,report,path,pin)
    digest = write(root/"full-cost.json",sheet)
    result = bound.inspect(root,"cost",digest)
    same(result["binding"],report["binding"],"candidate")
    for key,row in report["items"].items():
        same(result["items"][key]["status"],"PASSED" if key=="Q04" and pin!=INCOMPLETE else row["status"],key)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--capture",type=Path)
    group.add_argument("--review",nargs=2,metavar=("FILE","SHA256"))
    parser.add_argument("--directory",type=Path)
    args = parser.parse_args()
    if args.capture:
        attempts = capture()
        data = dict(commit=migration.CLIENT_FIX,prior=PRIOR,source=sources(),archive=bound.TASKS,attempts=attempts)
        with candidate.checkout(migration.CLIENT_FIX) as tree:
            try:
                data["summary"] = assess(attempts,tree)
            finally:
                print(write(args.capture,data))
        return 0
    if not args.directory:
        parser.error("a fresh replay directory is required")
    path,pin = args.review
    raw = Path(path).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),pin,"cost observations")
    root = args.directory
    report = replay_terms(root)
    target = root/"cost.observations.json"
    with target.open("xb") as out:
        out.write(raw)
    result = extend(root,report,target,pin)
    print(result["status"],result["counts"],result["review_sha256"],write(root/"verdict.json",result))
    return int(result["status"]!="PASSED")


if __name__=="__main__":
    raise SystemExit(main())
