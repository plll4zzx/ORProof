"""Verify the domains and Mathlib order of the exact frozen vector proofs."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from . import (bound_review as bound, criteria_review, host_controls as prior, modeling_review,
               theorem_review, vector_order as vector)
from .acceptance import candidate, decision, migration, oracle, replay
from .acceptance.oracle import identity, require
from .input_review import encode
from .layer_review import same, write
from formal import kernel, named

ROOT = Path(__file__).resolve().parents[1]
PROBE = Path(__file__).with_name("frozen_terms_probe.py")
PRIOR = "56afe11216e9710edf28b339a9932299ee97dbf85a68bd41f9846204f58a6b26"
HOST = "d308f65fba90ba57b69b0f124100af8b095e14d53bc88e52ae1228a9b0c96b18"
MODELING = "9692ce17c830ff094dd5d4e13582674f2be6274365e11d792c68a1201c532216"
THEOREMS = "49a77dfc3daacaf60cc9594f8bc532346509c8be5f4bc1ffd90dfc05fab44e9d"
FILES = ("formal/ORProof/VectorTask.lean","formal/ORProof/Reachability.lean","formal/ORProof/Named.lean",
         "formal/bridge/VectorOrder.lean","formal/named.py","formal/kernel.py","core/problem/definedness.py",
         "checks/vector_order.py","checks/frozen_terms_probe.py","checks/frozen_terms.py")
AUDITS = ("ORProof.VectorTask.evalDomain","ORProof.VectorTask.evaluateDomain",
          "ORProof.VectorTask.referenceDomain","ORProof.VectorTask.totalDomain",
          "ORProof.VectorTask.exitLeast","ORProof.VectorTask.exitGreatest",
          "reviewAllDomains","reviewDecisions","reviewSites","reviewReferenceDomain","reviewExit",
          "reviewOrder","reviewEmpty","reviewShortCircuit","reviewInvalid",*named.AUDITS)


def text(path):
    return path.read_text(encoding="utf8")


def sources():
    return {p:kernel.digest(text(ROOT/p)) for p in FILES}


def helpers():
    # Only append review lemmas to the proof text. All operational definitions
    # and decoding macros come from the frozen import, never the review tree.
    source = text(ROOT/FILES[0])
    marker = "/-- Safety of every reached partial operation"
    require(source.count(marker)==1,"domain lemma boundary")
    domains = source[source.index(marker):]
    bridge,order = text(ROOT/FILES[3]).split("\n\n",1)
    blocks = [text(ROOT/p).split("\n",1)[1] for p in FILES[1:3]]
    # Mathlib reserves the short name in commands.
    blocks[0] = blocks[0].replace("(variables s)", "(ORProof.VectorTask.variables s)")
    return bridge,"\n".join(["namespace ORProof.VectorTask","open ORProof.Semantics",domains,*blocks,order])


def compose(row,docs):
    imports,lemmas = helpers()
    opt = row["decision"]["optimum"]["rat"][0]
    ref = row["decision"]["benchmark"]["rat"][0]
    point, = row["decision"]["point"].values()
    value = row["decision"]["objective"]["rat"][0]
    status = str(row["decision"]["status"]=="proved").lower()
    direction = "Least" if json.loads(docs["problem"])["direction"]=="minimize" else "Greatest"
    raw = " ".join(json.dumps(docs[k],ensure_ascii=False) for k in ("problem","instance","contract"))
    report = row["domains"]
    appendix = f"""
open ORProof.VectorTask
def reviewed : Model := readVectorModel {raw}
theorem reviewExit : Exit reviewed {json.dumps(point)} ({value}) ({opt}) ({ref}) {status} := sourceExit
theorem reviewOrder : Is{direction} (values reviewed) ({opt}) :=
  exit{direction} reviewExit (by decide +kernel)
theorem reviewAllDomains : ∀ p, ORProof.Semantics.inside (ORProof.VectorTask.variables reviewed) p →
    ModelDomain reviewed p := totalDomain (v := ({opt})) (by decide +kernel)
theorem reviewReferenceDomain : ∀ t, reviewed.bound = some t → Domain reviewed [] [] t :=
    referenceDomain sourceReference
theorem reviewDecisions : (ORProof.Semantics.box (ORProof.VectorTask.variables reviewed)).length =
    {report["decisions"]} := by decide +kernel
theorem reviewSites : domainSites reviewed = some {vector.literal_sites(report)} := by decide +kernel
def zeroDivision : Tree := .binary "ceil_div" (.lit 1) (.lit 0)
def badIndex : Tree := .binary "at" (.global reviewed.decision) (.lit 0)
theorem reviewEmpty :
    eval reviewed [] [] (.fold "sum" (.lit 0) badIndex (.lit 9)) = some 0 ∧
    eval reviewed [] [] (.fold "maximum" (.lit 0) zeroDivision (.lit 9)) = some 9 := by decide +kernel
theorem reviewShortCircuit :
    eval reviewed [] [] (.binary "and" (.lit 0) badIndex) = some 0 ∧
    eval reviewed [] [] (.binary "or" (.lit 1) zeroDivision) = some 1 := by decide +kernel
theorem reviewInvalid :
    eval reviewed [] [] (.binary "and" (.lit 1) badIndex) = none ∧
    eval reviewed [] [] (.binary "or" (.lit 0) zeroDivision) = none ∧
    eval reviewed [] [] (.fold "maximum" (.lit 0) (.lit 9) zeroDivision) = none := by decide +kernel
"""
    appendix += named.obligations(docs["problem"],docs["contract"])
    appendix += "".join(f"run_cmd ORProof.audit `{name}\n" for name in AUDITS)
    return imports+"\n"+row["module"]+"\n"+lemmas+"\n"+appendix+vector.MODULES


def render(tree):
    proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(PROBE)],cwd=tree,
                          capture_output=True,timeout=120)
    require(not proc.returncode and not proc.stderr,"frozen renderer")
    return json.loads(proc.stdout,object_pairs_hook=decision._unique)


def documents(tree,name):
    spec,_ = oracle.inputs(tree,name)
    return {k:text(tree/spec["imports"][k]["path"]) for k in ("problem","instance","contract")}


def dependencies(tree):
    bridge = tree/"formal/bridge"
    same([kernel.digest(text(bridge/p)) for p in ("lake-manifest.json","lakefile.toml")],
         [vector.MANIFEST,vector.CONFIG],"frozen bridge lock")
    same([text(bridge/p) for p in ("lake-manifest.json","lakefile.toml","lean-toolchain")],
         [text(vector.BRIDGE/p) for p in ("lake-manifest.json","lakefile.toml","lean-toolchain")],"bridge identity")
    packages = vector.packages(vector.BRIDGE)
    version = subprocess.check_output(["lean","--version"],text=True).strip()
    require(version.startswith("Lean (version 4.19.0,"),"toolchain")
    roots = {k:(vector.BRIDGE/".lake/packages"/k/".lake/build/lib/lean").resolve() for k in packages}
    roots["ORProofF0"] = (tree/"formal/.lake/build/lib/lean").resolve()
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,roots.values())))
    roots["lean"] = (Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/"lib/lean").resolve()
    return packages,version,roots,env


def inventory(log,roots):
    entries = {}
    count = []
    for line in log.splitlines():
        if line.startswith("ORPROOF_COUNT "):
            count.append(int(line.split()[1]))
        if not line.startswith("ORPROOF_IMPORT "):
            continue
        _,name,location = line.split(" ",2)
        require(kernel.NAME.fullmatch(name) and name not in entries,"module name")
        path = Path(location).resolve(strict=True)
        suffix = Path(*name.split(".")).with_suffix(".olean")
        owners = [k for k,root in roots.items() if root/suffix==path]
        require(len(owners)==1,"unknown import "+name)
        entries[name] = [owners[0],sha256(path.read_bytes()).hexdigest()]
    same(count,[len(entries)],"module coverage")
    for name,owner in (("Init.Prelude","lean"),("ORProof.VectorTask","ORProofF0"),
                       ("Mathlib.Order.Bounds.Basic","mathlib"),("Mathlib.Data.Int.Order.Basic","mathlib")):
        same(entries[name][0],owner,"dependency "+name)
    return entries


def verify(tree):
    packages,version,roots,env = dependencies(tree)
    built = kernel.lake(tree/"formal","build","ORProof.VectorTask")
    require(built.returncode==0,"build frozen vector semantics")
    def check(code,names):
        proc = subprocess.run(["lean","--stdin"],input=code,cwd=tree,env=env,text=True,
                              capture_output=True,timeout=180)
        require(not proc.stderr,"Lean transport")
        status,axioms = kernel.audit_result(proc.returncode,proc.stdout,names)
        return status,axioms,proc.stdout
    archive,pin = replay.transcript(bound.BASE/"tasks.zip",migration.CLIENT_FIX)
    same(pin,bound.TASKS,"original tasks")
    data = render(tree)
    same(sorted(data),sorted(["schedule","pack","schedule-longest","pack-swapped"]),"vector roster")
    modules = None
    failures = {}
    for name,rows in data.items():
        task = archive[name]
        docs = documents(tree,name)
        spec,src = oracle.inputs(tree,name)
        oracle.linkage(tree,archive,name,spec)
        oracle.vectors(spec,src,task,name)
        same(len(rows),len(task["changes"])+1,"edit count")
        for i,row in enumerate(rows):
            idx = task["compiled"] if i else archive[name+"-index"]
            for k in ("task","revision","program"):
                same(row[k],idx[k+"_ref"],"frozen "+k)
            report = row["domains"]
            same([report[k+"_ref"] for k in ("task","revision","instance","contract")],
                 [idx[k+"_ref"] for k in ("task","revision","instance","contract")],"domain binding")
            same(report["digest"],identity(report["schema"],{k:v for k,v in report.items() if k!="digest"}),"domain record")
            same([report["decisions"],row["decision"]["checked_points"]],[2**src["instance"]["n"]]*2,"decision box")
            same(row["producer"],kernel.digest(row["module"]),"original proof digest")
            if i==len(rows)-1:
                same(row["producer"],task["proof"]["module"],"archive module")
                for k in ("status","point","objective","optimum","benchmark","direction","source_check"):
                    same(row["decision"][k],task["proof"][k],"archived "+k)
            combined = compose(row,docs)
            names = [*row["names"],*AUDITS]
            status,axioms,log = check(combined,names)
            require(status=="accepted" and kernel.valid_audit(names,axioms),"domain and order "+name+" "+status)
            current = inventory(log,roots)
            if modules is None:
                modules = current
            same(current,modules,"same compiled dependencies")
            if name=="schedule" and not i:
                sites = vector.literal_sites(report)
                fewer = vector.literal_sites(dict(report,goals=report["goals"][:-1]))
                for label,old,new in (("omitted",sites,fewer),("short_circuit",'(.binary "and" (.lit 0) badIndex)',
                                       '(.binary "and" (.lit 1) badIndex)')):
                    same(combined.count(old),1,"mutation point")
                    altered = combined.replace(old,new)
                    bad,_,output = check(altered,names)
                    require(bad=="forbidden_axiom" and "error: tactic 'decide' proved that the proposition" in output
                            and "is false" in output.splitlines() and "ORPROOF_FORBIDDEN sorryAx" in output,
                            "negative kernel review")
                    failures[label] = dict(module=kernel.digest(altered),status=bad,failed_decision=True)
            row.pop("module")
            row.update(combined=kernel.digest(combined),axioms=axioms)
    same(packages,vector.packages(vector.BRIDGE),"package drift")
    return dict(commit=migration.CLIENT_FIX,prior=PRIOR,tasks=pin,checker=sources(),packages=packages,
                version=version,modules=modules,proofs=data,refusals=failures)


def capture():
    with candidate.checkout(migration.CLIENT_FIX) as tree:
        return verify(tree)



def replay_host(root):
    report = prior.replay_trials(root)
    name = "host-controls.json"
    raw = (bound.BASE/"close-05"/name).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),HOST,"host observation")
    with (root/name).open("xb") as out:
        out.write(raw)
    return prior.extend(root,report,root/name,HOST)


def compare(record,fresh):
    same([record[k] for k in ("commit","prior","tasks","checker")],
         [migration.CLIENT_FIX,PRIOR,bound.TASKS,sources()],"review scope")
    same(record,fresh,"independent kernel reconstruction")
    same(sorted(record["refusals"]),["omitted","short_circuit"],"missing countercheck")
    for r in record["refusals"].values():
        require(r["status"]=="forbidden_axiom" and r["failed_decision"] is True,"invalid rejection")
    rows = [row for n in ("schedule","pack","schedule-longest","pack-swapped") for row in record["proofs"][n]]
    require(len(rows)==6 and len({row["revision"] for row in rows})==6,"revision roster")
    for row in rows:
        require(kernel.valid_audit([*row["names"],*AUDITS],row["axioms"]),"untrusted declaration")
    return rows


def extend(root,report,path,pin):
    same(report["review_sha256"],PRIOR,"prior sheet")
    sheet = decision._read(root/"full-host.json",PRIOR)
    same(sheet["binding"],report["binding"],"candidate")
    model = decision._read(root/"full-modeling.observations.json",MODELING)
    theorem = decision._read(root/"full-theorems.observations.json",THEOREMS)
    modeling_review.verify(model,dict(report,review_sha256=model["prior"]))
    proof = criteria_review.verify(theorem_review,theorem,dict(report,review_sha256=theorem["prior"]))["R22"]
    data = decision._read(path,pin)
    rows = compare(data,capture())
    counts = [[r["domains"]["decisions"],len(r["domains"]["goals"])] for r in rows]
    rejected = [data["refusals"][k]["failed_decision"] for k in ("omitted","short_circuit")]
    layers = dict(R02=dict(positive=([[8,11],[8,11],[32,6],[32,6],[8,8],[32,6]],counts),
                           negative=([True,True],rejected),
                           independent=([True]*6,["reviewAllDomains" in r["axioms"] and
                                                   "reviewReferenceDomain" in r["axioms"] for r in rows])),
                  R22=dict(positive=(["minimize"]*2+["maximize"]*2+["minimize","maximize"],
                                     [r["decision"]["direction"] for r in rows]),
                           negative=proof["checks"]["negative"],independent=proof["checks"]["independent"],
                           translation=([True]*6,[{"sourceMeaning","reviewOrder","reviewExit","reviewBinding",
                                                   "reviewMeaning","reviewBenchmark"}<=r["axioms"].keys() for r in rows])))
    for key,old,name,digest,gap,reason in (
            ("R02",model,"modeling",MODELING,modeling_review.DOMAIN_GAP,
             "对全部声明决策证明可达操作有定义，复核参照、空归约与短路，漏项及触及非法索引均被拒"),
            ("R22",theorem,"theorems",THEOREMS,proof["gap"],
             "以冻结语义重建原证明，核对具名变量翻译、Mathlib 极值、全部导入和公理，并重审改程序与漏分支反例")):
        same(sheet["items"][key],dict(status="PENDING",reason=gap),"prior gap")
        rule = report["items"][key]
        same(rule["status"],"PENDING","existing decision")
        registered = dict.fromkeys(old["registered"]["groups"][key],"passed")
        same(rule["observed"],registered,"test binding")
        observations = {}
        for label,(expected,actual) in dict(layers[key],registered=(registered,rule["observed"])).items():
            original = label=="registered" or (key=="R22" and label in ("negative","independent"))
            observations[label] = dict(command="python -B -m checks.frozen_terms --review",
                                       input=key+" "+bound.TASKS,expected=encode(expected),actual=encode(actual),
                                       artifact=digest if original else pin)
        item = dict(status="PASSED",reviewer="checks.frozen_terms",reason=reason,
                    scope="M1 两个整数向量实例的初始版、修订版和两个对照，外部独立核验",
                    trust="信任原文提取、JSON 解码、程序解释器、Lean、Lake 及已登记编译依赖。"
                          "只核验本组实例的模型和参照翻译，不涵盖通用编译器、算法族、运行时精化或发布。",
                    observations=observations,artifacts=[dict(file=path.name,sha256=pin),
                        dict(file="full-"+name+".observations.json",sha256=digest)])
        decision._check_item(root.resolve(),key,rule,item)
        sheet["items"][key] = item
    digest = write(root/"full-terms.json",sheet)
    result = bound.inspect(root,"terms",digest)
    same(result["binding"],report["binding"],"candidate identity")
    for key,row in report["items"].items():
        same(result["items"][key]["status"],"PASSED" if key in layers else row["status"],key)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--capture",type=Path)
    group.add_argument("--review",nargs=2,metavar=("FILE","SHA256"))
    parser.add_argument("--directory",type=Path)
    args = parser.parse_args()
    if args.capture:
        print(write(args.capture,capture()))
        return 0
    if not args.directory:
        parser.error("a fresh replay directory is required")
    path,pin = args.review
    raw = Path(path).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),pin,"term observations")
    root = args.directory
    report = replay_host(root)
    target = root/"terms.json"
    with target.open("xb") as out:
        out.write(raw)
    result = extend(root,report,target,pin)
    print(result["status"],result["counts"],result["review_sha256"],write(root/"verdict.json",result))
    return int(result["status"]!="PASSED")


if __name__=="__main__":
    raise SystemExit(main())
