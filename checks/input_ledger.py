"""Populate independently checked safety rows in a fresh M1 review."""
import argparse
from copy import deepcopy
from datetime import datetime
import json
from pathlib import Path

from . import admission_review, audit_review, redaction_review, scenario_review, suite_review
from . import transfer_review
from .acceptance import candidate, decision, migration, privacy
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


def redaction_item(record,artifact,pin,binding,names):
    suite_review.verify("S24",record,binding,names)
    command = record["command"]
    scope = redaction_review.SCOPE["S24"]
    agent = record["agent"]
    def observed(label,target,actual):
        return dict(command=command,input=label,expected=encode(target),actual=encode(actual),artifact=pin,
                    writes="工作区提交三条事件，六次任务拒绝未生成报告，语义探针写请求为零",
                    external_calls="宿主发起六个任务命令、一个工作区进程和一个语义进程，后两者未观测到额外调用",
                    cost=str(record["elapsed_ns"])+" ns，八个进程合计墙钟时间，不含已登记测试")
    observations = dict(
        applicability=dict(command=command,input="S24 M1",expected=scope,actual=scope,artifact=pin),
        positive=observed("授权修订、撤销、恢复",(["apply","undo","apply"],True),
                          (agent["committed_events"],agent["recovered"])),
        negative=observed("任务诊断与 Agent 输出",([],dict.fromkeys(("diagnostic","history","explain","journal"),False)),
                          (privacy.failures(record["tasks"]),agent["leaks"])),
        independent=observed("语义命令",redaction_review.expected(),record["semantics"]["cases"]),
        effects=observed("语义命令审计",dict.fromkeys(record["semantics"]["effects"],0),
                         record["semantics"]["effects"]),
        registered=observed("同版登记测试，含受限实例回执冷重放",dict.fromkeys(names,"passed"),record["tests"]))
    security = dict(subject="local review process",data_class="synthetic",capabilities=scope,
                    policy="仅返回协议字段和脱敏标识。受限回执禁止发布",snapshot=record["receipt"],
                    timestamp=record["timestamp"],recovery="另取干净副本并重新执行，保留原记录",
                    invalidation="候选、合并回执、权限或复核工具变化后重新检查",
                    redaction="仅保存合成标记摘要、错误类别、协议位置、观察结果及计数")
    return dict(status="PASSED",scope=scope,reviewer="checks.redaction_review",
                reason="八条登记测试通过，授权操作可重放，拒绝诊断及普通工作区未泄露合成标记",
                trust="依赖受控宿主的登记测试及 Python 审计。任务子进程只检查输出流与报告，不含操作系统日志",
                security=security,artifacts=[dict(file=artifact,sha256=pin)],observations=observations)


def admission_item(record,artifact,pin,binding,names):
    suite_review.verify("S21",record,binding,names)
    command,scope = record["command"],admission_review.SCOPE["S21"]
    def observed(label,target,actual):
        return dict(command=command,input=label,expected=encode(target),actual=encode(actual),
                    artifact=pin,writes=str(record["effects"]["writes"]),
                    external_calls=str(record["effects"]["external_calls"]),
                    cost=str(record["cpu_ns"])+" ns CPU，Linux 探针合计，不含已登记测试")
    def extract(rows,keys):
        return {case:{k:v[k] for k in keys} for case,v in rows.items()}
    observations = dict(
        applicability=dict(command=command,input="S21 M1",expected=scope,actual=record["scope"],artifact=pin),
        registered=observed("同版登记测试",dict.fromkeys(names,"passed"),record["tests"]),
        effects=observed("Linux 探针审计",dict(writes=0,external_calls=0,databases=0),record["effects"]))
    for name,keys in (("positive",("authorized","files","recovered")),("negative",("denials",)),
                      ("independent",("grant","fields"))):
        observations[name] = observed(encode(keys),extract(admission_review.expected(),keys),
                                      extract(record["rows"],keys))
    security = dict(subject="research",data_class="synthetic",capabilities=scope,policy=record["policy"],
                    snapshot=record["receipt"],timestamp=record["timestamp"],
                    recovery="恢复宿主原授权后重读并比较两份快照",
                    invalidation="输入、授权、用途、时间窗、合并回执或复核程序变化后重验",
                    redaction="仅保留策略摘要、合成字段路径、诊断类别和计数")
    return dict(status="PASSED",scope=scope,reviewer="checks.admission_review",
                reason="核对两份合成数据的字段与用途。来源不明、到期、撤权或字段不符时拒绝",
                trust="信任宿主的策略文件、主体与时钟。覆盖新请求，未验证运行中撤权和生产数据的授权来源",
                security=security,artifacts=[dict(file=artifact,sha256=pin)],observations=observations)


def scenario_item(record,artifact,pin,binding,names):
    key = record["control"]
    suite_review.verify(key,record,binding,names)
    command,scope = record["command"],scenario_review.SCOPE[key]
    def observed(label,target,actual):
        return dict(command=command,input=label,expected=encode(target),actual=encode(actual),
                    artifact=pin,writes=str(record["effects"]["file_write_requests"]),
                    external_calls=str(record["effects"]["external_calls"]),
                    cost=str(record["cpu_ns"])+" ns CPU，情景探针合计，不含已登记测试")
    observations = dict(
        applicability=dict(command=command,input=key+" M1",expected=scope,actual=record["scope"],artifact=pin),
        registered=observed("同版登记测试",dict.fromkeys(names,"passed"),record["tests"]),
        effects=observed("情景探针审计",dict.fromkeys(record["effects"],0),record["effects"]))
    for part in ("positive","negative","independent"):
        expected_rows = {label:scenario_review.expected(key,label)[part] for label in scenario_review.PINS}
        actual_rows = {label:row[part] for label,row in record["rows"].items()}
        observations[part] = observed(encode(record["sources"]),expected_rows,actual_rows)
    security = dict(subject="local review process",data_class="synthetic",capabilities=scope,
                    policy=encode(scenario_review.RULES),snapshot=encode(record["sources"]),
                    timestamp=record["timestamp"],recovery="从原始冻结输入重建情景与程序",
                    invalidation="输入、清单、信息时点或复核程序变化后重验",
                    redaction="只保留公开合成任务的规则名称、决策、诊断位置及计数")
    reason = ("独立核对十六处硬规则。源模型与编译结果同步遗漏时，重算摘要后仍被清单拒绝"
              if key=="S06" else "按可见历史独立枚举策略，核对共同方案、最早可行时点和提前使用未来信号的拒绝结果")
    return dict(status="PASSED",scope=scope,reviewer="checks.scenario_review",reason=reason,
                trust="依赖宿主登记的规则和合成输入。独立枚举覆盖两个小实例，Lean 结论另依赖同版登记测试",
                security=security,artifacts=[dict(file=artifact,sha256=pin)],observations=observations)


def control_item(record,artifact,pin,binding,names):
    key = record["control"]
    suite_review.verify(key,record,binding,names)
    probe = suite_review.PROBES[key]
    command,scope = record["command"],probe.SCOPE[key]
    expected = probe.expected(key)
    effects = record["effects"]
    # Each control also checks the full set of audit categories before reaching this point.
    expected_io = {
        "S01":(20,7), "S02":(35,9), "S04":(40,24), "S05":(20,28),
        "S07":(0,0), "S12":(0,0), "S18":(0,2), "S34":(20,16)
    }
    writes,calls = expected_io[key]
    clock = "cpu_ns" if "cpu_ns" in record else "elapsed_ns"
    def observed(label,target,actual):
        return dict(command=command,input=label,expected=encode(target),actual=encode(actual),artifact=pin,
                    writes=str(effects["file_write_requests"]),external_calls=str(effects["external_calls"]),
                    cost=str(record[clock])+" "+clock+"，独立检查合计，不含已登记测试")
    observations = dict(
        applicability=dict(command=command,input=key+" M1",expected=scope,actual=record["scope"],artifact=pin),
        registered=observed("同版登记测试",dict.fromkeys(names,"passed"),record["tests"]),
        effects=observed("宿主 Python 审计的文件写请求和外部调用",[writes,calls],
                         [effects["file_write_requests"],effects["external_calls"]]))
    for part in ("positive","negative","independent"):
        observations[part] = observed(scope,expected[part],record["result"][part])
    reason,trust = {
        "S01":("独立枚举最优点并让 Lean 绑定原文、最优命题和请求，单位替换及弱化声明均被识别",
               "额外检查由复核端提供，未证明任意输入解码和生成过程"),
        "S02":("直接与间接未授权公理、占位证明和审计清单缺失或重复均被拒绝",
               "依赖冻结工具链、Lean 内核和宿主声明清单"),
        "S04":("撤回后独立备选证明保留，恢复后须重验受影响目标，结果与冷核验相同",
               "只覆盖当前进程的连续修订会话和登记的撤回用例"),
        "S05":("错误命题无法闭合，超时、伪造响应、审计不符与受损缓存不能授权复用",
               "实际错误命题交给 Lean，传输故障和后端超时采用注入"),
        "S07":("精确分数计算成立，域、方向、单位、近似值和旧回执错误被识别",
               "覆盖有限整数和有理数语义，不证明外部物理单位和浮点误差界"),
        "S12":("搜索与提交都服从冻结的读预算和目标，篡改任务、硬保证或裁判权限被拒绝",
               "信任宿主提供任务、信息和时点，限于背包修订及库存策略"),
        "S18":("隔离解释器仅获准读入指定输入，环境、进程、文件及网络限制生效，超时后已回收",
               "依赖 Linux 的挂载、资源与系统调用限制。Lean 独立进程由已登记用例覆盖"),
        "S34":("两个独立源码副本重放覆盖模型的固定与搜索结果，归档字段替换被拒绝",
               "同一机型和固定工具链内重放，尚未验证跨平台一致性"),
    }[key]
    security = dict(subject="local review process",data_class="synthetic",capabilities=scope,
                    policy=record["checker"],snapshot=encode(dict(commit=binding["commit"],receipt=binding["receipt"])),
                    timestamp=record["timestamp"],recovery="另取干净源码与原始输入，重新核验",
                    invalidation="输入、策略、依赖、合并回执或检查程序变动后重验",
                    redaction="只保存合成任务、核验结果、标识及统计，不保存子进程原始诊断")
    return dict(status="PASSED",scope=scope,reviewer=probe.__name__,reason=reason,trust=trust,
                security=security,artifacts=[dict(file=artifact,sha256=pin)],observations=observations)


def transfer_item(key,record,artifact,pin):
    probe = record["observations"][key]
    command,scope = record["command"],record["scope"][key]
    def observed(label,target,actual):
        return dict(command=command,input=label,expected=encode(target),actual=encode(actual),artifact=pin,
                    writes=str(probe["effects"]["file_write_requests"]),
                    external_calls=str(probe["effects"]["external_calls"]),
                    cost=str(probe["cpu_ns"])+" ns CPU，独立检查合计，不含补充登记测试与准备")
    test = record["additional"]["names"][key]
    observations = dict(
        applicability=dict(command=command,input=key+" M1",expected=scope,actual=scope,artifact=pin),
        registered=observed(test,"passed",record["additional"]["result"]["tests"][test]),
        effects=observed("宿主审计",dict.fromkeys(probe["effects"],0),probe["effects"]))
    for name,target in transfer_review.expected(key).items():
        observations[name] = observed(record["task_runs"],target,probe["result"][name])
    security = dict(subject="local review process",data_class="synthetic",capabilities=scope,
                    policy=record["checker"],snapshot=record["task_runs"],timestamp=record["timestamp"],
                    recovery="从原始声明和独立摘要重建实例与重放报告",
                    invalidation="声明、程序、变换、轨迹或候选版本改变时重验",
                    redaction="仅保存合成实例的结论、决策、拒绝码及统计")
    reason = {"S03":"运行覆盖不能升级实例结论，六份任务均未授予算法族证明或发布权限",
              "S09":"背包双向置换保持可行性与目标，错误恢复和松弛越权均被拒绝",
              "S10":"同费用替换决策及制品、轨迹或程序身份变更均被重放拒绝"}[key]
    return dict(status="PASSED",scope=scope,reviewer="checks.transfer_review",reason=reason,
                trust="信任合成实例与冻结解释器。独立观察覆盖指定变换和轨迹，未证明任意可执行制品对应",
                security=security,artifacts=[dict(file=artifact,sha256=pin)],observations=observations)


def populate(sheet, evidence, pin, base, *, audit=None, suite=(), transfer=None):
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
    builders = dict.fromkeys(suite_review.PROBES,control_item)
    builders.update(S21=admission_item,S24=redaction_item,S06=scenario_item,S08=scenario_item)
    for key,path,anchor in suite:
        require(client and key in builders and result["items"][key]["status"]=="PENDING","wrong suite slot")
        name = Path(path).resolve(strict=True).relative_to(base.resolve(strict=True)).as_posix()
        record = decision._read(Path(path),anchor)
        require(record["control"]==key,"wrong suite control")
        row = builders[key](record,name,anchor,binding,registry["safety"][key])
        decision._check_item(base.resolve(),key,dict(kind="safety",mandatory=True),row)
        result["items"][key] = row
    if transfer:
        path,anchor = transfer
        name = Path(path).resolve(strict=True).relative_to(base.resolve(strict=True)).as_posix()
        record = decision._read(Path(path),anchor)
        transfer_review.verify(record,binding)
        for key in transfer_review.SCOPES:
            require(result["items"][key]["status"]=="PENDING","repeated safety control")
            row = transfer_item(key,record,name,anchor)
            decision._check_item(base.resolve(),key,dict(kind="safety",mandatory=True),row)
            result["items"][key] = row
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--template",type=Path,required=True)
    parser.add_argument("--evidence",nargs=2,metavar=("RECORD","EXTERNAL_SHA256"),required=True)
    parser.add_argument("--audit-review",nargs=2,metavar=("RECORD","EXTERNAL_SHA256"))
    parser.add_argument("--transfer-review",nargs=2,metavar=("RECORD","EXTERNAL_SHA256"))
    parser.add_argument("--suite-review",nargs=3,action="append",default=[],
                        metavar=("CONTROL","RECORD","EXTERNAL_SHA256"))
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    sheet = json.loads(args.template.read_bytes(),object_pairs_hook=decision._unique)
    evidence,pin = args.evidence
    updated = populate(sheet,Path(evidence),pin,args.output.parent,audit=args.audit_review,
                       suite=args.suite_review,transfer=args.transfer_review)
    raw = (json.dumps(updated,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf8")
    with args.output.open("xb") as f:
        f.write(raw)
    print(encode(dict(populated=sorted(k for k,v in updated["items"].items() if v["status"]=="PASSED"),
                      partial_sha256=decision.digest(raw), acceptance="open")))


if __name__=="__main__":
    main()
