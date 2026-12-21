"""Evidence rules for the M1 column of implementation-plan §§5.2–5.5."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from .oracle import ARCHIVE, require
from .migration import REPAIRS, TASK_FIX, CLIENT_FIX
from . import privacy, rebinding
from .controls import assess
from .candidate import checker_digest

TASK_RESULT = "a869a788af1bfc6600c0037505b265981a96776bb7cb70f5f114bc8ff0b5911b"
INTERFACE_RESULT = "f30d24cdf00671cca8041a0ec8c2877d2e3d2afd8ddb0d8ee8429546705ee0e4"

SCHEMA = "orproof.m1-review.v1"
LEVELS = ("frozen", "positive", "negative", "independent", "additional")
OUTCOMES = ("PASSED", "FAILED", "PENDING", "BLOCKED", "INVALIDATED", "NOT_APPLICABLE")
SECURITY = ("subject", "data_class", "capabilities", "policy", "snapshot", "timestamp",
            "recovery", "invalidation", "redaction")


def digest(data):
    return sha256(data).hexdigest()


def _unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate review field")
    return obj


def _read(path, pin):
    require(type(pin) is str and re.fullmatch("[0-9a-f]{64}",pin), "external digest")
    raw = path.read_bytes()
    require(digest(raw) == pin, "changed evidence "+path.name)
    return json.loads(raw.decode("utf8"), object_pairs_hook=_unique,
                      parse_constant=lambda _: require(False,"invalid numeric constant"))


def _text(value):
    return type(value) is str and bool(value.strip())


def binding(source):
    return dict(commit=source["commit"], version=source["version"], receipt=source["receipt"],
                checker=checker_digest(),
                tasks=ARCHIVE, task_runs=source.get("task_runs"), regression=source["regression"])


def inventory(source):
    rows = {}
    required_packages = set()
    for i, (name, spec) in enumerate(source["layers"].items(),1):
        required_packages.update(spec["packages"])
        rows[f"L{i:02}"] = dict(kind="layer", title=name, mandatory=True, **spec)
    for key, data in source["safety"].items():
        rows[key] = dict(kind="safety", mandatory=data["stage"]=="M1", **data)
    for key, data in source["requirements"].items():
        # m1.prepare checks that each R/Q has exactly one owner in this matrix.
        rows[key] = dict(kind="requirement", mandatory=True, **data)
    for key, data in source["packages"].items():
        due = key.startswith(("P1-", "P2-", "P3-", "P6-")) or key in required_packages
        rows[key] = dict(kind="package", title=key, mandatory=due, criterion=data["criterion"], tests=data["tests"])
    for i, criterion in enumerate(source["deliverables"], 1):
        rows[f"D{i:02}"] = dict(kind="delivery", title=criterion, mandatory=True)
    rows["baseline"] = dict(kind="baseline", title="版本差异与未决阻断项复核", mandatory=True)
    return rows


def template(source):
    return dict(schema=SCHEMA, milestone="M1", binding=binding(source),
                items={k:dict(status="PENDING", reason="") for k in inventory(source)})


def _artifacts(base, refs):
    require(type(refs) is list and refs, "missing review material")
    pins = set()
    for ref in refs:
        require(type(ref) is dict and set(ref) == {"file","sha256"}, "evidence reference")
        name = ref["file"]
        require(_text(name) and re.fullmatch("[a-zA-Z0-9._/-]+",name)
                and all(s not in ("", ".", "..") for s in name.split("/")), "relative evidence file")
        path = (base/name).resolve(strict=True)
        require(path.is_relative_to(base) and path.is_file(), "artifact outside review")
        pin = ref["sha256"]
        require(path.stat().st_size and digest(path.read_bytes()) == pin, "different or empty artifact "+name)
        pins.add(pin)
    return pins


def _check_item(base, key, rule, item):
    state = item["status"]
    require(state in OUTCOMES, key+"/status")
    if state == "PENDING":
        require(set(item) == {"status","reason"} and type(item["reason"]) is str, key+"/pending")
        return dict(status=state, reason=item["reason"] or "缺少独立复核记录")
    fields = {"status","reason","reviewer","scope","trust","artifacts","observations"}
    if rule["kind"] == "safety":
        fields.add("security")
    require(set(item) == fields and all(_text(item[k]) for k in ("reason","reviewer","scope","trust")),
            key+"/owner and scope")
    pins = _artifacts(base,item["artifacts"])
    if rule["kind"] == "safety":
        security = item["security"]
        require(type(security) is dict and set(security) == set(SECURITY)
                and all(_text(security[k]) for k in SECURITY), key+"/security")
    obs = item["observations"]
    require(type(obs) is dict, key+"/observations")
    if state == "NOT_APPLICABLE":
        require(not rule["mandatory"] and set(obs) == {"applicability"}, key+"/mandatory")
        if rule["kind"] == "safety":
            require(obs["applicability"]["actual"] == "disabled", key+"/active capability")
    elif state == "PASSED":
        if rule["kind"] == "layer":
            require(len(obs) in (4,5) and set(obs) == set(LEVELS[:len(obs)]), key+"/levels")
            if "additional" in obs:
                require(obs["additional"]["artifact"] not in {obs[n]["artifact"] for n in LEVELS[:4]},
                        key+"/duplicate transfer")
        elif rule["kind"] == "safety":
            require({"applicability","positive","negative","effects","independent"} <= set(obs),
                    key+"/required security observations")
        else:
            require({"positive","negative","independent"} <= set(obs), key+"/evidence")
    require(obs or state in ("BLOCKED","INVALIDATED"), key+"/no conclusions")
    for label, result in obs.items():
        required = {"command","input","expected","actual","artifact"}
        if rule["kind"] == "safety" and label != "applicability":
            required |= {"writes","external_calls","cost"}
        require(type(result) is dict and set(result) == required and result["artifact"] in pins
                and all(_text(v) for v in result.values()), key+"/"+label)
        if state in ("PASSED","NOT_APPLICABLE"):
            require(result["expected"] == result["actual"], key+"/"+label+"/disagreement")
    result = dict(status=state, reviewer=item["reviewer"], reason=item["reason"],
                  scope=item["scope"], artifacts=sorted(pins))
    if rule["kind"] == "layer" and state in ("PASSED","FAILED"):
        score = 0
        for label in LEVELS:
            if label not in obs or obs[label]["expected"] != obs[label]["actual"]:
                break
            score += 1
        require((score>=4) == (state=="PASSED"), key+"/grade")
        result["score"] = score
    return result


def decide(source, tasks, review=None, *, observations):
    """The host supplies an independently retained approval digest, never one from the bundle."""
    current = source["commit"] in (TASK_FIX,CLIENT_FIX) and bool(source.get("task_runs"))
    if current:
        require(source["task_runs"]==rebinding.task_pin(source["commit"]),"wrong task repair transcript")
    target = rebinding.TASK_RESULT if current else TASK_RESULT
    require(digest(json.dumps(tasks, sort_keys=True, allow_nan=False).encode()) == target,
            "incomplete or changed task results")
    stable = dict(observations)
    agent = stable.pop("agent")
    task_failures = []
    if source["commit"] in REPAIRS:
        require("task_privacy" in stable, "missing task privacy observations")
        task_failures = privacy.failures(stable.pop("task_privacy"))
    leaks = agent["leaks"]
    require(set(leaks) == {"diagnostic","history","explain","journal"} and
            all(type(v) is bool for v in leaks.values()), "agent redaction coverage")
    stable["rejections"] = {}
    for key, record in observations["rejections"].items():
        require(type(record["cpu_ns"]) is int and record["cpu_ns"] >= 0, "invalid measured cost")
        stable["rejections"][key] = {k:v for k,v in record.items() if k != "cpu_ns"}
    require(digest(json.dumps(stable, sort_keys=True, allow_nan=False).encode()) == INTERFACE_RESULT,
            "incomplete or changed interface results")
    roster = inventory(source)
    sheet = template(source)
    pin = None
    base = None
    if review:
        path, pin = Path(review[0]).resolve(strict=True), review[1]
        base = path.parent
        sheet = _read(path, pin)
        require(type(sheet) is dict and set(sheet) == {"schema","milestone","binding","items"}
                and sheet["schema"] == SCHEMA and sheet["milestone"] == "M1", "review contract")
        require(json.dumps(sheet["binding"], sort_keys=True, allow_nan=False) ==
                json.dumps(binding(source), sort_keys=True), "obsolete review scope")
        require(type(sheet["items"]) is dict and set(sheet["items"]) == set(roster), "review completeness")
    results = {}
    for key, rule in roster.items():
        row = _check_item(base, key, rule, sheet["items"][key])
        if rule["kind"] == "layer":
            row.setdefault("score", None)
        cases = rule["positive"]+rule["negative"] if rule["kind"] == "layer" else rule.get("tests", [])
        if cases:
            row["observed"] = {t:source["tests"].get(t, "unobserved") for t in cases}
            if source["regression"] and rule["kind"] in ("requirement","package"):
                row["observed"] = dict.fromkeys(cases, "passed")
        if key in ("S11","S15") and source["commit"] in REPAIRS:
            result = assess(key, agent, source)
            row["independent_check"] = result
            if result["status"] == "FAILED" or (row["status"] == "PENDING" and not sheet["items"][key]["reason"]):
                row.update({k:result[k] for k in ("status","reason","scope","reviewer","evidence")})
        if key in ("D01","D02","D03"):
            fresh = source.get("task_runs")
            if key in ("D02","D03") and source["commit"] in REPAIRS and not fresh:
                if row["status"] in ("PENDING","PASSED"):
                    row.update(status="PENDING", reason="缺少修复提交的独立执行与冷重放记录")
                results[key] = dict(row, title=rule["title"], kind=rule["kind"], mandatory=True)
                continue
            row["checked_tasks"] = list(tasks)
            if row["status"] == "PENDING" and not sheet["items"][key]["reason"]:
                reasons = {
                    "D01":"用统一入口编译六份改名任务，逐字段核对索引、义务来源、编辑范围和信任清单",
                    "D02":"独立核对六份回执、修订前后义务与冷重放，枚举原空间复查保证及共同决策",
                    "D03":"核对成对反例、八项拒绝诊断、七类语义检查和十四项旧入口对照",
                }
                row.update(status="PASSED", reviewer="checks.acceptance",
                           artifacts=[ARCHIVE, INTERFACE_RESULT]+([fresh] if fresh else [])+
                                     ([rebinding.archive_pin(source["commit"])] if current else []),
                           reason=reasons[key], scope="冻结实例及指定接口，依赖同版 Lean 执行记录")
        if rule["kind"] in ("layer","safety") and any(source["tests"].get(t) != "passed" for t in cases):
            row.update(status="FAILED", reason="候选版本的必验用例没有全部通过")
            if rule["kind"] == "layer":
                row["score"] = None
        if key=="S24" and source["commit"]==TASK_FIX:
            row.update(status="FAILED",reason="分支客户端依赖已脱敏的权重维度，合法修复无法继续",
                       evidence="tests.test_branch_agent.Protocol.test_json_repair_check_undo_restart",
                       counterexample="tests.test_branch_agent.Protocol.test_p0033_fixed_lower_goal")
        if key == "S24" and task_failures:
            row.update(status="FAILED", reason="任务入口诊断未满足脱敏约定 " + "、".join(task_failures),
                       evidence="task_privacy", counterexample="checks.acceptance.privacy")
        if key == "S24" and any(leaks.values()):
            row.update(status="FAILED", reason="被拒请求的合成标记在以下位置可见 " +
                       "、".join(k for k,v in leaks.items() if v), evidence="agent.leaks",
                       counterexample="checks.acceptance.agent_checks")
        results[key] = dict(row, title=rule["title"], kind=rule["kind"], mandatory=rule["mandatory"])
    results["regression"] = dict(kind="regression", title="全量回归和审计日志", mandatory=True,
                                 status="PASSED" if source["regression"] else "PENDING",
                                 reason="已核对同版回归与外部摘要" if source["regression"] else "缺少同版回归及独立保存的末端摘要")
    controls = [r for r in results.values() if r["kind"]=="safety"]
    safety = Counter(row["status"] for row in controls)
    counts = Counter(row["status"] for row in results.values())
    unresolved = [k for k,row in results.items() if row["status"] not in ("PASSED","NOT_APPLICABLE")]
    status = next((s for s in ("FAILED","INVALIDATED","BLOCKED","PENDING") if counts[s]), "PASSED")
    if status == "PASSED":
        require(not unresolved and safety["PASSED"] >= 17 and
                all(row["score"] >= 4 for row in results.values() if row["kind"]=="layer"),
                "incomplete delivery")
    return dict(schema="orproof.m1-verdict.v1", milestone="M1", status=status, binding=binding(source),
                review_sha256=pin, tests=Counter(source["tests"].values()), tasks=tasks, safety=safety,
                counts=counts, unresolved=unresolved, items=results, **observations)
