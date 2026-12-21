"""Audit the frozen preregistration and every paired outcome of the M1 archive replay."""
import argparse
from collections import Counter
from datetime import datetime
import json
from pathlib import Path
import subprocess
import sys

from . import bound_review as bound, close_business, gate_review, scale_review as scale
from .acceptance import candidate, decision, migration
from .acceptance.oracle import identity, require
from .input_review import encode
from .layer_review import same, write

PROBE = Path(__file__).with_name("trial_controls_probe.py")
PRIOR = "fde16b784c054ba637eadfe6b18f1e2a24c00817755502fbef11e2c53740d1ba"
GATES = "7164165ea5e9c516a94d1c95d3322048676ac8ea343bd4a9d395c03656a0751e"
CONTROLS = {
    "S31":"读取试验结果前按外部摘要重建目标、对照、顺序、预算、种子及阈值，拒绝变更",
    "S33":"按 162 个预登记位置核对全部试验和六类配对，拒绝漏报超时、剔除未达标记录和隐去退化",
}


def sources():
    return {p.name:decision.digest(p.read_bytes().replace(b"\r\n",b"\n"))
            for p in (PROBE,Path(__file__),Path(scale.__file__))}


def capture():
    with candidate.checkout(migration.CLIENT_FIX) as tree:
        proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(PROBE),scale.SCHEDULE,scale.ARCHIVE],
                              cwd=tree,capture_output=True,timeout=600)
        require(not proc.returncode and not proc.stderr,"trial replay")
    return dict(commit=migration.CLIENT_FIX,prior=PRIOR,checker=sources(),
                observed=json.loads(proc.stdout,object_pairs_hook=decision._unique))


def paired(archive,summary):
    """Reconstruct the six comparisons directly from worker outcomes, preserving ties."""
    same(scale.recount(archive),[162,135,27,True],"trial denominator")
    same([summary["trials"],summary["admitted"],len(summary["tiers"])],[162,135,3],"coverage")
    names = ["direct -> flow","direct -> cooperative","flow -> cooperative",
             "cooperative -> no_catalog","cooperative -> no_rewrite","cooperative -> no_reuse"]
    changes,losses = [],Counter()
    for i,tier in enumerate(summary["tiers"]):
        rows = [r for r in archive["rows"] if r["tier"]==i]
        same(sorted(tier["contrasts"]),sorted(names),"contrasts")
        by_key = {(r["seed"],r["repeat"],r["mode"]):r for r in rows}
        for name in names:
            left,right = name.split(" -> ")
            observed = tier["contrasts"][name]
            counts = Counter()
            deltas = []
            for r in rows:
                if r["mode"]!=left:
                    continue
                seed,rep = r["seed"],r["repeat"]
                other = by_key[seed,rep,right]
                same(r["input"],other["input"],"paired instance")
                if not (r["admitted"] and other["admitted"]):
                    counts["lost" if r["admitted"] else "gained" if other["admitted"] else "neither"] += 1
                    continue
                cost,moved = (b-a for a,b in zip(r["score"],other["score"]))
                counts["worse" if (cost,moved)>(0,0) else "tie" if (cost,moved)==(0,0) else "better"] += 1
                deltas.append(dict(seed=seed,repeat=rep,cost_delta=cost,moved_delta=moved,
                                   elapsed_delta_ns=other["elapsed_ns"]-r["elapsed_ns"],
                                   first_delta_ns=other["first_feasible_ns"]-r["first_feasible_ns"]))
                if (cost,moved)>(0,0):
                    changes.append([cost,moved,name,i,seed,rep,r["score"],other["score"]])
            losses[name] += counts["lost"]
            expected = dict(n=9,common=len(deltas),deltas=deltas or None,
                            **{k:counts[k] for k in ("lost","gained","neither","better","worse","tie")})
            same(observed,expected,"paired losses and deterioration")
    worst = max(c[:2] for c in changes)
    return dict(worse=len(changes),lost={k:v for k,v in losses.items() if v},
                worst=sorted(c for c in changes if c[:2]==worst))


def assess(data):
    same([data["commit"],data["prior"],data["checker"]],[migration.CLIENT_FIX,PRIOR,sources()],"trial source")
    run = data["observed"]
    with candidate.checkout(migration.CLIENT_FIX) as tree:
        files = [(tree/"examples/portfolio"/name).read_bytes().replace(b"\r\n",b"\n")
                 for name in ("repeated.json","repeated-results.json")]
    plan,archive = map(json.loads,files)
    pins = list(map(decision.digest,files))
    matrix = archive["manifest"]
    same(plan,matrix["plan"],"plan")
    same(identity("allocation.schedule.v2",{k:v for k,v in matrix.items() if k!="id"}),scale.SCHEDULE,"schedule")
    same(identity("allocation.repetitions",{k:v for k,v in archive.items() if k!="digest"}),scale.ARCHIVE,"runs")
    same(run["summary"],archive["summary"],"regenerated report")
    same([run["initial"],run["final"]],[pins,pins],"source or archive changed")
    require(datetime.fromisoformat(run["stamp"]).tzinfo is not None and
            type(run["cpu_ns"]) is int and run["cpu_ns"]>0,"clock")
    same(run["effects"],dict(writes=0,external_calls=0,solves=0),"trial effects")
    breakdown = paired(archive,run["summary"])
    worst = [[0,12,"flow -> cooperative",2,507,r,[411,11],[411,23]] for r in range(3)]
    errors = run["errors"]
    cases = ("threshold","seed","budget","order","control","omit_timeout","only_success","hide_worst")
    same(sorted(errors),sorted(cases),"refusal inventory")
    checks = dict(
        S31=dict(positive=(scale.SCHEDULE,run["schedule"]),
                 negative=([["E_STUDY","/schedule"]]*4+[["E_STUDY","/modes"]],[errors[k] for k in cases[:5]]),
                 independent=([162,9,6,3],[len(matrix["schedule"]),len(matrix["cases"]),
                                           len(plan["modes"]),plan["repeats"]])),
        S33=dict(positive=(scale.ARCHIVE,run["digest"]),
                 negative=([["E_STUDY","/schedule"]]+[["E_REPLAY","/study"]]*2,[errors[k] for k in cases[5:]]),
                 independent=(dict(worse=9,lost={"cooperative -> no_rewrite":9},worst=worst),breakdown)))
    for key,values in checks.items():
        for label,(expected,actual) in values.items():
            same(actual,expected,key+"/"+label)
    return checks


def replay_gates(root):
    report = close_business.replay(root)
    name = "gates.observations.json"
    raw = (bound.BASE/"close-03"/name).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),GATES,"gates observation")
    with (root/name).open("xb") as out:
        out.write(raw)
    return gate_review.extend(root,report,name,GATES)


def extend(root,report,path,pin):
    same(report["review_sha256"],PRIOR,"prior review")
    sheet = decision._read(root/"full-gates.json",PRIOR)
    same(sheet["binding"],report["binding"],"candidate")
    data = decision._read(path,pin)
    checks = assess(data)
    run = data["observed"]
    for key,reason in CONTROLS.items():
        rule = report["items"][key]
        same(rule["status"],"PENDING","prior result")
        same(sheet["items"][key],dict(status="PENDING",reason=""),"prior decision")
        values = dict(checks[key],applicability=("replay","replay"),effects=([0,0,0],
                      [run["effects"][k] for k in ("writes","external_calls","solves")]))
        observations = {}
        for label,(expected,actual) in values.items():
            row = dict(command="python -B -m checks.trial_controls --capture",input=key+" "+scale.SCHEDULE,
                       expected=encode(expected),actual=encode(actual),artifact=pin)
            if label!="applicability":
                row.update(writes=encode(run["effects"]["writes"]),external_calls=encode(run["effects"]["external_calls"]),
                           cost=encode(dict(cpu_ns=run["cpu_ns"])))
            observations[label] = row
        scope = "M1 已知整数规模实验的冻结归档重放，六种配置、九个输入、三次重复"
        security = dict(subject="local replay",data_class="synthetic",capabilities=scope,policy=scale.SCHEDULE,
                        snapshot=scale.ARCHIVE,timestamp=run["stamp"],recovery="从只读原始记录重建全部行",
                        invalidation="计划、运行记录或复核器变化均须重审",redaction="只记录合成汇总、错误位置和计数")
        item = dict(status="PASSED",reviewer="checks.trial_controls",scope=scope,reason=reason,security=security,
                    trust="信任外部登记摘要、本地审计钩子和归档的硬件记录。限本次预登记重放，不证明原始采集时间或未见题隔离。",
                    observations=observations,artifacts=[dict(file=path.name,sha256=pin)])
        decision._check_item(root.resolve(),key,rule,item)
        sheet["items"][key] = item
    digest = write(root/"full-trials.json",sheet)
    result = bound.inspect(root,"trials",digest)
    same(result["binding"],report["binding"],"candidate identity")
    for key,row in report["items"].items():
        same(result["items"][key]["status"],"PASSED" if key in CONTROLS else row["status"],key)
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
        assess(data)
        return 0
    if not args.directory:
        parser.error("a fresh replay directory is required")
    path,pin = args.review
    raw = Path(path).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),pin,"trial observations")
    root = args.directory
    report = replay_gates(root)
    target = root/"trial-controls.json"
    with target.open("xb") as out:
        out.write(raw)
    result = extend(root,report,target,pin)
    print(result["status"],result["counts"],result["review_sha256"],write(root/"verdict.json",result))
    return int(result["status"]!="PASSED")


if __name__=="__main__":
    raise SystemExit(main())
