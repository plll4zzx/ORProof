"""Populate independently checked input and audit rows in a fresh M1 review."""
import argparse
from copy import deepcopy
from datetime import datetime
import json
from pathlib import Path

from . import audit_review
from .acceptance import candidate, decision, migration
from .input_review import SCOPES, COMMAND, checker, encode, expected, require, status


def item(data, key, artifact, pin):
    rows = data["rows"][key]
    target = expected(key)
    actual = {k:r["actual"] for k,r in rows.items()}
    cost = str(sum(r["cpu_ns"] for r in rows.values()))+" ns CPU"
    effects = {k:r["effects"] for k,r in rows.items()}
    fields = {"S13":("same_semantics","same_result","replay","editable","proof_absent"),
              "S16":("exact","recovered","submitted","charges")}
    def part(cases, positive):
        return {k:{f:v for f,v in row.items() if (f in fields[key])==positive}
                for k,row in cases.items()}

    def observation(label, desired, observed):
        # All observations refer to the same measured execution. Do not sum their costs.
        return dict(command=data["command"], input=label, expected=encode(desired), actual=encode(observed),
                    artifact=pin, writes=str(sum(r["file_write_requests"] for r in effects.values())),
                    external_calls=str(sum(r["external_calls"] for r in effects.values())), cost=cost)

    scope = SCOPES[key]
    snapshot = {k:{f:v for f,v in row.items() if f not in ("effects","cpu_ns","actual")}
                for k,row in rows.items()}
    tests = {k:data["suite"]["tests"][k] for k in data["names"][key]}
    observations = dict(
        applicability=dict(command=data["command"], input=key+" M1", expected=scope, actual=data["scope"][key],
                           artifact=pin),
        positive=observation("accepted inputs",part(target,True),part(actual,True)),
        negative=observation("rejected inputs",part(target,False),part(actual,False)),
        independent=observation(encode(snapshot),target,actual),
        registered=observation("registered tests",dict.fromkeys(tests,"passed"),tests),
        effects=observation("observed probes", {k:dict.fromkeys(r,0) for k,r in effects.items()},effects))
    security = dict(subject=data["subject"], data_class=data["data_class"], capabilities=scope,
                    policy=encode(target), snapshot=encode(snapshot), timestamp=data["timestamp"],
                    recovery=data["recovery"], invalidation="输入、授权、基线或复核程序变化后重新核验",
                    redaction=data["redaction"])
    reason = ("程序注释不改变执行与编辑权限，旧摘要和伪造证明均被拒绝" if key=="S13" else
              "文件和请求上限生效，拒绝后仍能提交合法修改且只扣一次额度")
    return dict(status="PASSED", scope=scope, reviewer=data["reviewer"], trust=data["trust"],
                reason=reason, security=security, artifacts=[dict(file=artifact,sha256=pin)],
                observations=observations)


def audit_item(record, artifact, pin, version, tests, *, client_repair):
    audit_review.verify(record, version, tests, client_repair=client_repair)
    scope = audit_review.SCOPE
    command = record["command"]
    def observation(label, desired, observed, phase="reader"):
        counts = record[phase]["effects"]
        return dict(command=command, input=label, expected=encode(desired), actual=encode(observed),
                    artifact=pin, writes=str(counts["file_write_requests"]),
                    external_calls=str(counts["external_calls"]), cost=str(record[phase]["cpu_ns"])+" ns CPU")

    ref, _, _ = audit_review.reference(version,tests,record["anchors"]["run"])
    observations = dict(
        applicability=dict(command=command,input="S35 M1",expected=scope,actual=record["scope"],artifact=pin),
        registered=observation("S35 registered tests",dict.fromkeys(tests,"passed"),
                               record["report"]["tests"],"writer"),
        positive=observation("retained failure",audit_review.expected(),record["replay"]["result"]),
        negative=observation("mutations and missing credentials",audit_review.MUTATIONS,
                             record["replay"]["rejected"]),
        independent=observation("reconstructed final checkpoint",ref,record["anchors"]["head"]),
        publication=observation("written files",["events","report"],sorted(record["published"]),"writer"),
        effects=observation("read-only replay",True,record["unchanged"]))
    security = dict(subject=record["actor"],data_class="synthetic",capabilities=scope,
                    policy="固定运行标识，排他创建日志，独立保管摘要，重放只读",
                    snapshot=encode(record["anchors"]),timestamp=record["timestamp"],
                    recovery="用新运行标识和新路径重跑。不得从残缺日志自取末端摘要",
                    invalidation="程序、候选、登记清单、身份或外部凭据变化后重验",
                    redaction="仅留任务与测试标识、事件、运行环境查询类别、摘要和计数")
    return dict(status="PASSED", reviewer="checks.audit_review", scope=scope,
                reason="独立重建九条事件，识别预设基线错误，拒绝十一种篡改或无效凭据",
                trust="信任本机 Python 审计、宿主身份登记和独立凭据保管。试验不签收整次回归",
                security=security,artifacts=[dict(file=artifact,sha256=pin)],observations=observations)


def populate(sheet, evidence, pin, base, *, audit=None):
    binding = sheet["binding"]
    commit = binding["commit"]
    client = commit == migration.CLIENT_FIX
    require(sheet["schema"]==decision.SCHEMA and sheet["milestone"]=="M1" and
            commit in (migration.TASK_FIX,migration.CLIENT_FIX) and binding["checker"]==candidate.checker_digest(),
            "wrong template")
    require(all(r==dict(status="PENDING",reason="")
            for r in sheet["items"].values()), "expected an empty review")
    name = evidence.resolve(strict=True).relative_to(base.resolve(strict=True)).as_posix()
    data = decision._read(evidence,pin)
    permitted = {checker()}
    if not client:
        # Only the archived 495e294 run used the original single-candidate checker.
        permitted.add("9b3754bea9ece1bb0f96b132dd2ca5152e2154684e4d2115f4584879a7e1db41")
    command = COMMAND + (" --client-repair" if client else "")
    require(data["schema"]=="orproof.input-review.v1" and data["checker"] in permitted and
            data["commit"]==commit and data["version"]==binding["version"] and
            data["version"]["baseline"]==migration.PINS[commit] and
            data["scope"]==SCOPES and data["command"]==command and data["milestone"]=="M1" and
            data["expected"]=={k:expected(k) for k in SCOPES} and data["acceptance"]=="open"
            and datetime.fromisoformat(data["timestamp"]).tzinfo is not None, "wrong evidence scope")
    tree = migration._read(commit)
    registry = json.loads(tree["checks/m1.json"])
    # Regression is derived by the final verifier, never filled in by a reviewer.
    slots = set(json.loads(tree["checks/requirements.lock.json"])) | set(json.loads(tree["checks/packages.json"]))
    slots |= {f"{kind}{i:02}" for kind,n in (("S",35),("L",len(registry["layers"])),("D",4))
              for i in range(1,n+1)}
    require(set(sheet["items"])==slots | {"baseline"},"wrong review inventory")
    names = {k:registry["safety"][k] for k in SCOPES}
    result = deepcopy(sheet)
    for key in names:
        require(result["items"][key]==dict(status="PENDING",reason=""), "missing review slot")
        require(status(data,key,names)==data["controls"][key]=="PASSED","failed "+key)
        row = item(data,key,name,pin)
        decision._check_item(base.resolve(), key, dict(kind="safety",mandatory=True),row)
        result["items"][key] = row
    if audit:
        path, anchor = audit
        name = Path(path).resolve(strict=True).relative_to(base.resolve(strict=True)).as_posix()
        row = audit_item(decision._read(Path(path),anchor),name,anchor,binding["version"],
                         registry["safety"]["S35"],client_repair=client)
        decision._check_item(base.resolve(),"S35",dict(kind="safety",mandatory=True),row)
        result["items"]["S35"] = row
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--template",type=Path,required=True)
    parser.add_argument("--evidence",nargs=2,metavar=("RECORD","EXTERNAL_SHA256"),required=True)
    parser.add_argument("--audit-review",nargs=2,metavar=("RECORD","EXTERNAL_SHA256"))
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    sheet = json.loads(args.template.read_bytes(),object_pairs_hook=decision._unique)
    evidence,pin = args.evidence
    updated = populate(sheet,Path(evidence),pin,args.output.parent,audit=args.audit_review)
    with args.output.open("x",encoding="utf8",newline="\n") as f:
        json.dump(updated,f,ensure_ascii=False,indent=2,allow_nan=False)
        f.write("\n")
    print(encode(dict(populated=sorted(k for k,v in updated["items"].items() if v["status"]=="PASSED"),
                      acceptance="open")))


if __name__=="__main__":
    main()
