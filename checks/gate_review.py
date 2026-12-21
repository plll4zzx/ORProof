"""Audit B14 simulated adoption, feedback and interruption on the registered M1 tree."""
import argparse
from copy import deepcopy
from datetime import datetime
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from . import bound_review as bound, close_business as prior, dispatch_review
from .acceptance import candidate, decision, migration
from .acceptance.oracle import identity, require
from .input_review import encode
from .layer_review import same, write

PROBE = Path(__file__).with_name("gate_observations.py")
HISTORY = "67010870058c36f0a31e079987b3b931e8220a148eaa798af589ba1f9919584e"
EVENTS = "d0206d42201416bddca1663e7a7c4fa6de161e247e8eff474b269df5e9375b72"
CONTROLS = {
    "S20":"写入事件后使检查点更新中断。整笔回滚，拒绝串用其他任务，再从外部检查点恢复",
    "S26":"重验当前方案与情景。漏情景、超计划反馈、过期且违反产能的旧解不得采用",
    "S27":"同一检查点的两个写入者中，新产能先提交。旧决定不得落库",
    "S28":"采购与调度分开批准，拒绝计划方自批，撤销后禁止沿用",
    "S29":"确认与采用各重复一次，均只产生一次效果。同号异量被拒，恢复后状态一致",
    "S30":"仅在原方案仍合规时沿用，失效、过期或撤权后转人工",
}
SCOPE = "M1 合成 B14，单机本地角色、模拟采用及 SQLite 日志，真实发布关闭"
TRUST = "信任合成事件角色、时间、Python 审计钩子和 SQLite。计量限探针进程，不含准备和清理，不核定真实审批。"
COMMAND = "python -B -m checks.gate_review"


def source():
    return {p.name:decision.digest(p.read_bytes().replace(b"\r\n",b"\n")) for p in (Path(__file__),PROBE)}


def capture():
    cases = {}
    with candidate.checkout(migration.CLIENT_FIX) as root:
        for key in ("trace",*CONTROLS):
            with TemporaryDirectory() as tmp:
                proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(PROBE),
                                       str(Path(tmp)/"events.sqlite"),key],cwd=root,capture_output=True,timeout=120)
                require(not proc.returncode and not proc.stderr,"gate probe "+key)
                cases[key] = json.loads(proc.stdout,object_pairs_hook=decision._unique)
            require(not Path(tmp).exists(),"disposable journal cleanup")
    return dict(commit=migration.CLIENT_FIX,prior=HISTORY,events=EVENTS,checker=source(),
                scope=SCOPE,observations=cases,acceptance="open")


def journal(manifest, events, rows):
    """Compute the expected contents of all four SQLite columns and the separate tail."""
    same(len(rows),len(events),"journal count")
    token = identity("agent-workspace.v1",manifest)
    entries = []
    def wire(value):
        return json.dumps(value,sort_keys=True,separators=(",",":"),allow_nan=False)
    for i,(item,row) in enumerate(zip(events,rows)):
        command = dict(index=i,event=identity("decision.input.v1",item))
        same([row[k] for k in ("index","input","at","id","source","kind")],
             [i,command["event"],*[item[k] for k in ("at","id","source","kind")]],"journal event")
        head = identity("decision.transition.v1",[token,row])
        token = identity("agent.checkpoint.v1",[token,command,head,row])
        entries.append([i+1,wire(command),head,wire(row)])
    return [len(rows),len(rows),token,identity("review.events",entries)]


def assess(data, facts):
    same([data[k] for k in ("commit","prior","events","checker","scope","acceptance")],
         [migration.CLIENT_FIX,HISTORY,EVENTS,source(),SCOPE,"open"],"gate scope")
    dispatch_review.assess(facts)
    trace = {k:v for k,v in facts["report"].items() if k not in ("id","proof")}
    manifest,rows = trace["manifest"],trace["results"]
    events = facts["stream"]["events"]
    cases = data["observations"]
    require(set(cases)==set(CONTROLS)|{"trace"},"control roster")
    n = dict(trace=42,S20=5,S26=10,S27=6,S28=28,S29=11,S30=9)
    for key,entry in cases.items():
        same([entry["case"],entry["task"],entry["events"]],
             [key,dispatch_review.TASK,identity("events",events)],"case binding")
        require(datetime.fromisoformat(entry["stamp"]).tzinfo is not None and
                type(entry["cpu_ns"]) is int and entry["cpu_ns"]>0,"clock")
        effects = entry["effects"]
        connections = effects["journal_connections"]
        require(type(connections) is int and connections>0,"missing journal audit")
        same(effects,dict(journal_connections=connections,other_databases=0,file_write_requests=0,
                          external_calls=0),"unexpected side effects")
        observed = entry["observed"]
        commands = deepcopy(events[:n[key]])
        records = rows[:n[key]]
        if key=="S27":
            commands[-1] = dict(events[17],at=1820,data=dict(events[17]["data"],effective=1820))
            records[-1] = observed["replacement"]
            same([records[-1]["state"]["base"],records[-1]["outcome"]["status"]],["loss2","observed"],"new supply")
        if key=="S30":
            commands[4]["data"]["until"] = commands[8]["at"]
            records[4:] = observed["changed"]
            same([records[4]["outcome"]["until"],records[5]["outcome"]["status"],records[8]["outcome"]["status"]],
                 [commands[8]["at"],"simulated_adoption","manual"],"expired grant")
        same(observed["writes"],journal(manifest,commands,records),key+"/durable effects")
        if key=="S20":
            same(observed["new"],journal(manifest,events[:6],rows[:6]),"recovery")
        elif key!="trace":
            same(observed["restored"],True,"restart")
            if key!="S30":
                same(observed["unchanged"],True,"refusal changed journal")
    full = cases["trace"]["observed"]
    same([full["receipt"],full["cold"],full["same_after_read"],full["release"]],
         [identity("decision.trace",trace),True,True,"withheld"],"cold restart or release")
    observed = {k:v["observed"] for k,v in cases.items()}
    out = [r["outcome"] for r in rows]
    checks = {}

    def record(key, positive,negative,independent):
        values = dict(positive=positive,negative=negative,independent=independent)
        for name,(expected,value) in values.items():
            same(value,expected,key+"/"+name)
        checks[key] = values

    fault = observed["S20"]
    record("S20",(True,fault["recovered"]),(["E_JOURNAL","E_SCOPE"],[fault["error"],fault["foreign"]]),
           ([True,5,6],[fault["rolled_back"],fault["writes"][0],fault["new"][0]]))
    safety = observed["S26"]
    record("S26",(["simulated_adoption",True,["B","C"]],[out[14]["status"],out[14]["audit"]["feasible"],safety["cases"]]),
           (["E_PROVENANCE","E_EVENT","E_EVENT"],[safety[k] for k in ("omission","physical","rejected")]),
           (["withheld",["BR02"]],[out[18]["status"],out[18]["audit"]["failed_rules"]]))
    race = observed["S27"]
    record("S27",("observed",race["replacement"]["outcome"]["status"]),
           (["E_STALE",5],[race["rejected"],race["pending"]]),([False,True],[race["eligible"],race["unchanged"]]))
    record("S28",(dict(dispatch="repairGrant",procurement="buy"),out[29]["approvals"]),
           (["E_AUTHORITY",["missing_procurement"]],[observed["S28"]["rejected"],out[27]["reasons"]]),
           (["planner","dispatch","procurement","revoked",False],
            [events[25]["source"],events[26]["source"],events[28]["source"],out[35]["status"],rows[35]["state"]["eligible"]]))
    record("S29",([5,10],[out[6]["first"],out[11]["first"]]),("E_DUPLICATE",observed["S29"]["rejected"]),
           ([1,[5,14,29]],[sum(map(sum,trace["state"]["completed"])),
                           [i for i,v in enumerate(out) if v["status"]=="simulated_adoption"]]))
    expired = observed["S30"]
    record("S30",(["continue_previous"]*2,[out[i]["status"] for i in (8,34)]),
           (["manual",["missing_dispatch"],"withheld"],[expired["status"],expired["reasons"],expired["release"]]),
           (["manual",False,"manual"],[out[20]["status"],out[20]["audit"]["feasible"],out[37]["status"]]))
    return checks


def populate(root,report,path,pin):
    same(report["review_sha256"],HISTORY,"prior sheet")
    sheet = decision._read(root/"full-business-review.json",HISTORY)
    same(sheet["binding"],report["binding"],"candidate")
    prior_facts = decision._read(root/"full-events.observations.json",EVENTS)["facts"]
    data = decision._read(path,pin)
    checks = assess(data,prior_facts)
    for key,reason in CONTROLS.items():
        same(sheet["items"][key],dict(status="PENDING",reason=""),"previous decision")
        same(report["items"][key]["status"],"PENDING","existing result")
        case,trace = (data["observations"][k] for k in (key,"trace"))
        writes = [r["observed"]["writes"] for r in (case,trace)]
        if key=="S20":
            writes.append(case["observed"]["new"])
        effects = [r["effects"] for r in (case,trace)]
        values = dict(checks[key],applicability=("simulation","simulation"),
                      effects=([0,0],[e["external_calls"] for e in effects]))
        observations = {}
        for label,(expected,actual) in values.items():
            row = dict(command=COMMAND,input=key+" "+EVENTS,expected=encode(expected),actual=encode(actual),artifact=pin)
            if label!="applicability":
                row.update(writes=encode(writes),external_calls=encode(effects),
                           cost=encode(dict(cpu_ns=[case["cpu_ns"],trace["cpu_ns"]])))
            observations[label] = row
        security = dict(subject="B14 synthetic host",data_class="synthetic",capabilities=SCOPE,
                        policy=case["task"],snapshot=case["events"],timestamp=case["stamp"],
                        recovery="检查点恢复并重算输入前缀",invalidation="角色、规则、事件或宿主变动时重验",
                        redaction="仅合成事件与计数，未导出数据库路径")
        item = dict(status="PASSED",reviewer="checks.gate_review",reason=reason,scope=SCOPE,trust=TRUST,
                    observations=observations,security=security,
                    artifacts=[dict(file=path.name,sha256=pin),dict(file="full-events.observations.json",sha256=EVENTS)])
        decision._check_item(root.resolve(),key,report["items"][key],item)
        sheet["items"][key] = item
    return sheet


def extend(root,report,name,pin):
    sheet = populate(root,report,root/name,pin)
    digest = write(root/"full-gates.json",sheet)
    result = bound.inspect(root,"gates",digest)
    same(result["binding"],report["binding"],"candidate")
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
        if args.directory:
            parser.error("capture does not require an existing ledger")
        print(write(args.capture,capture()))
        return 0
    if not args.directory:
        parser.error("a fresh replay directory is required")
    path,pin = args.review
    raw = Path(path).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),pin,"observation digest")
    root = args.directory
    report = prior.replay(root)
    name = "gates.observations.json"
    with (root/name).open("xb") as out:
        out.write(raw)
    result = extend(root,report,name,pin)
    print(result["status"],result["counts"],result["review_sha256"],write(root/"verdict.json",result))
    return int(result["status"]!="PASSED")


if __name__ == "__main__":
    raise SystemExit(main())
