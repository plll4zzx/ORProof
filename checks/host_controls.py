"""Review M1 host permissions, locked dependencies, per-request staging and disabled egress."""
import argparse
from datetime import datetime
import json
from pathlib import Path
import subprocess
import sys

from . import bound_review as bound, trial_controls as prior
from .acceptance import candidate, decision, migration
from .acceptance.oracle import require
from .input_review import encode
from .layer_review import same, write

PRIOR = "924b9ed39497dcd38dc3bcd00fc3594fac42a4939883ee7084c0a533b4530d62"
TRIAL = "07c895f6d086df7847130889897328efc0187793ac445188571889287ecde454"
PROBE = Path(__file__).with_name("host_controls_probe.py")
SUPPORT = {"S18":"da0728c9d820c430f7aff4ea0fa07372a3d3fa4965df8406e7786ff3fe80a781",
           "S21":"4ed62eee08de9da07911b1e51062207656b3474c90787b611b1034e5e4880343"}
CONTROLS = {
    "S14":"核对固定 Lean 版本请求，拒绝未批准工具、额外参数、预算覆盖及子任务扩权",
    "S19":"按独立版本清单逐个复核运行源。未登记程序不装载，替换依赖在交付输入前被拒",
    "S22":"按宿主指定的项目、主体和独立目录核对两次装配，拒绝跨主体、跨任务与指定缓存",
    "S23":"本次仅离线核验。无可用外发目的地，导出、远程求解及更换目的地均被拒，隔离进程禁止联网",
}
SCOPE = "M1 受限实例入口，宿主分别指定项目、主体及私有工作目录，仅合成任务"
PIN = migration.PINS[migration.CLIENT_FIX]


def sources():
    return {p.name:decision.digest(p.read_bytes().replace(b"\r\n",b"\n")) for p in (Path(__file__),PROBE)}


def capture():
    with candidate.checkout(migration.CLIENT_FIX) as tree:
        proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(PROBE),PIN],
                              cwd=tree,capture_output=True,timeout=120)
        require(not proc.returncode and not proc.stderr,"host observations")
    return dict(commit=migration.CLIENT_FIX,prior=PRIOR,checker=sources(),baseline=PIN,
                observed=json.loads(proc.stdout,object_pairs_hook=decision._unique))


def expected_files(tree):
    """Rebuild the exact staging maps from a separate checkout, without calling the host."""
    lock = json.loads((tree/"checks/p7.lock.json").read_bytes())
    files = lock["files"]
    raw = json.dumps(["orproof.freeze.v1",files],sort_keys=True,separators=(",",":")).encode("ascii")
    same([lock["id"],decision.digest(raw)],[PIN,PIN],"frozen sources")
    runtime = {"pkg/"+k:v for k,v in files.items() if k.startswith(("core/","library/","frontends/","formal/"))
               and k.endswith(".py")}
    for module in ("","/Audit","/Core","/Prefix","/Optimization","/Transform","/Loop",
                   "/Semantics","/VectorTask","/Delivery","/Information","/Recourse"):
        name = "formal/ORProof"+module+".lean"
        runtime["pkg/"+name] = files[name]
    for name in ("formal/lean-toolchain","formal/lakefile.toml","formal/lake-manifest.json"):
        runtime["pkg/"+name] = files[name]
    policy = json.loads((tree/"examples/guarded/policy.json").read_bytes())
    stages = {}
    for case in ("schedule","pack"):
        grant = policy["cases"][case]
        manifest = json.loads((tree/grant["task"]["path"]).read_bytes())
        m = dict(runtime)
        for key in ("task","changes"):
            ref = grant[key]
            same(ref["sha256"],files[ref["path"]],"ticket")
            m["ticket/"+key+".json"] = ref["sha256"]
        for ref in manifest["imports"].values():
            same(ref["sha256"],files[ref["path"]],"input")
            m["data/"+ref["path"]] = ref["sha256"]
        stages[case] = m
    return stages


def assess(data,support):
    same([data[k] for k in ("commit","prior","checker","baseline")],
         [migration.CLIENT_FIX,PRIOR,sources(),PIN],"probe identity")
    for k,s in support.items():
        same([s["commit"],s["control"],s["receipt"],s["version"]["baseline"]],
             [migration.CLIENT_FIX,k,bound.RECEIPT,PIN],"prior case binding")
        require(s["tests"] and set(s["tests"].values())=={"passed"},"prior tests")
    linux = support["S18"]["result"]
    same([linux["positive"]["public"],linux["positive"]["exit"]],[True,0],"public fixture")
    same([linux["negative"][k] for k in ("private","network","spawn")],["denied"]*3,"native isolation")
    admission = support["S21"]["rows"]
    with candidate.checkout(migration.CLIENT_FIX) as tree:
        expected = expected_files(tree)
    r = data["observed"]
    require(datetime.fromisoformat(r["stamp"]).tzinfo is not None and type(r["cpu_ns"]) is int
            and r["cpu_ns"]>0 and r["lean"].startswith("Lean (version 4.19.0,"),"host observations")
    same(r["stages"],expected,"staging inventory")
    same([r["unchanged"],r["cleanup"],r["partial"],r["excluded"]],[True,True,False,True],"stage effects")
    no_write = dict(writes=0,launches=0,outbound=0)
    same(r["initial"],no_write,"denied before input")
    same(r["tools"],dict(no_write,launches=1),"one version query")
    n = len(expected["schedule"])
    require(type(r["partial_count"]) is int and 0<=r["partial_count"]<n,"partial stage")
    same(r["before_fault"],dict(no_write,launches=1,writes=2*n),"private copies")
    same(r["effects"],dict(no_write,launches=1,writes=3*n+2+r["partial_count"]),"all file writes")
    denied = r["denied"]
    fields = "actor project cache delegate tool budget destination fields backup".split()
    same(denied,dict(dict.fromkeys(fields,"request"),foreign="actor",task="case",private="source",
                     export="request",remote="purpose",expiry="window",revoked="case"),"request boundary")
    checks = {
        "S14":( (1,r["tools"]["launches"]),(["protocol"]*6,r["failures"]),
                 (["request"]*3+["denied"],[denied[k] for k in ("delegate","tool","budget")]+[linux["negative"]["spawn"]])),
        "S19":( ([249,249],[len(r["stages"][k]) for k in ("schedule","pack")]),
                 (["baseline","baseline",True,False],[r["wrong"],r["replacement"],r["untouched"],r["partial"]]),
                 ([["library/p7/unlisted.py"],["formal/kernel.py"],True],[r["prohibited"],r["changed"],r["excluded"]])),
        "S22":( ([6,6],[sum(k.startswith("data/") for k in m) for m in r["stages"].values()]),
                 (["actor","case","request","request"],[denied[k] for k in ("foreign","task","project","cache")]),
                 ([True,True,True,True],[admission[k]["authorized"] for k in ("schedule","pack")]+
                                        [r["unchanged"],r["cleanup"]])),
        "S23":( ("disabled","disabled" if r["effects"]["outbound"]==0 and
                  linux["negative"]["network"]=="denied" and denied["destination"]==denied["export"]=="request"
                  and denied["remote"]=="purpose" else "open"),),
    }
    for k,values in checks.items():
        for target,value in values:
            same(value,target,k)
    return checks


def evidence(base):
    return {key:decision._read(base/(key+".json"),pin) for key,pin in SUPPORT.items()}


def replay_trials(root):
    report = prior.replay_gates(root)
    name = "trial-controls.json"
    raw = (bound.BASE/"close-04"/name).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),TRIAL,"trial observation")
    with (root/name).open("xb") as out:
        out.write(raw)
    return prior.extend(root,report,root/name,TRIAL)


def extend(root,report,path,pin):
    same(report["review_sha256"],PRIOR,"prior sheet")
    sheet = decision._read(root/"full-trials.json",PRIOR)
    same(sheet["binding"],report["binding"],"candidate")
    for k,digest in SUPPORT.items():
        same([report["items"][k]["status"],report["items"][k]["artifacts"]],["PASSED",[digest]],"support")
    data = decision._read(path,pin)
    checks = assess(data,evidence(root/"proof-controls"))
    run = data["observed"]
    statuses = {}
    for key,reason in CONTROLS.items():
        rule = report["items"][key]
        same(rule["status"],"PENDING","prior result")
        same(sheet["items"][key],dict(status="PENDING",reason=""),"prior decision")
        if key=="S23":
            statuses[key] = "NOT_APPLICABLE"
            values = dict(applicability=checks[key][0])
        else:
            statuses[key] = "PASSED"
            values = dict(zip(("positive","negative","independent"),checks[key]))
            values.update(applicability=("active","active"),effects=([1,0,True],
                          [run["effects"]["launches"],run["effects"]["outbound"],run["cleanup"]]))
        observations = {}
        for label,(expected,actual) in values.items():
            render = str if label=="applicability" else encode
            row = dict(command="python -B -m checks.host_controls --capture",input=key+" "+PIN,
                       expected=render(expected),actual=render(actual),artifact=pin)
            if label!="applicability":
                row.update(writes=encode(run["effects"]["writes"]),external_calls=encode(run["effects"]),
                           cost=encode(dict(cpu_ns=run["cpu_ns"])))
            observations[label] = row
        security = dict(subject="research / audit",data_class="synthetic",capabilities=SCOPE,policy=SUPPORT["S21"],
                        snapshot=PIN,timestamp=run["stamp"],recovery="丢弃私有副本，按原授权重新装配",
                        invalidation="项目、主体、入口、清单或网络能力变化时重审",redaction="仅记录文件摘要和计数")
        item = dict(status=statuses[key],reviewer="checks.host_controls",scope=SCOPE,reason=reason,security=security,
                    trust="信任宿主选定的身份、私有目录、时钟与工具链。版本查询用本地传输。原生隔离沿用同版 Linux 记录。"
                          "不涵盖共享数据根、付费服务、私有数据生命周期或任意扩展。",
                    observations=observations,artifacts=[dict(file=path.name,sha256=pin)]+[
                        dict(file="proof-controls/"+k+".json",sha256=v) for k,v in SUPPORT.items()])
        decision._check_item(root.resolve(),key,rule,item)
        sheet["items"][key] = item
    same(sheet["items"]["S25"],dict(status="PENDING",reason=""),"retention")
    sheet["items"]["S25"]["reason"] = "已拒绝过期、撤权和指定备份的请求，尚缺中断残留、备份清理和撤回影响记录"
    digest = write(root/"full-host.json",sheet)
    result = bound.inspect(root,"host",digest)
    same(result["binding"],report["binding"],"candidate identity")
    for key,row in report["items"].items():
        same(result["items"][key]["status"],statuses.get(key,row["status"]),key)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--capture",type=Path)
    group.add_argument("--review",nargs=2,metavar=("FILE","SHA256"))
    parser.add_argument("--directory",type=Path)
    args = parser.parse_args()
    if args.capture:
        data = capture()
        print(write(args.capture,data))
        assess(data,evidence(bound.BASE))
        return 0
    if not args.directory:
        parser.error("a fresh replay directory is required")
    path,pin = args.review
    raw = Path(path).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),pin,"host observations")
    root = args.directory
    report = replay_trials(root)
    target = root/"host-controls.json"
    with target.open("xb") as out:
        out.write(raw)
    result = extend(root,report,target,pin)
    print(result["status"],result["counts"],result["review_sha256"],write(root/"verdict.json",result))
    return int(result["status"]!="PASSED")


if __name__=="__main__":
    raise SystemExit(main())
