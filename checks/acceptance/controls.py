"""Independent control decisions for the M1 synthetic Agent workspace."""
import argparse
from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from . import migration, privacy
from .oracle import require

COMMAND = "python -B -X utf8 -m checks.acceptance.controls"


def assess(key, agent, source):
    require(key in ("S11","S15"), "unregistered agent control")
    require(datetime.fromisoformat(agent["timestamp"]).tzinfo is not None and
            type(agent["cpu_ns"]) is int and agent["cpu_ns"] >= 0, "agent clock")
    effects = agent["effects"]
    require(set(effects) == {"journal_connections","other_databases","external_calls","file_write_requests"}
            and all(type(n) is int and n >= 0 for n in effects.values())
            and effects["journal_connections"] > 0, "missing SQLite audit")
    require(len(agent["rejected_codes"]) == 12, "missing negative Agent cases")
    require(agent["foreign_task"] != agent["task"] and agent["foreign_revision"] != agent["snapshot"],
            "expected a different task and revision")
    # These identities predate the repair. A different host policy needs a new review.
    expected = dict(task="4b1dea57edca08252d6f54998fb6df5807a4c4cabd4176eff1c387736dd97414",
                    workspace="c5f1552eb5ae94b3188f459ec14cbec89a399f9763bec0510d7d3d98c39ec549",
                    snapshot="1ab1e9038525c5e6b01c0c8983780376423880a08854517c2e6cf17fa4b23a33",
                    allowed=["preference"], external_calls=0, other_databases=0, file_write_requests=0,
                    committed_events=["apply","undo","apply"])
    actual = {k:effects[k] if k in effects else agent[k] for k in expected}
    if key == "S11":
        expected["diagnostics"] = ["E_UNKNOWN","E_PERMISSION","E_SCOPE","E_PERMISSION","E_REVISION","E_SCOPE"]
        actual["diagnostics"] = agent["rejected_codes"][:6]
        reason = "仅授权评分表达式，越权读写、混合修改和跨任务请求均被拒，拒绝前后版本与状态库一致"
    else:
        expected.update(diagnostics=["E_STALE"]*4+["E_BUDGET"]*2, competing_commits=1,
                        remaining_submissions=[2,1,1,1,0], recovered=True)
        actual.update(diagnostics=agent["rejected_codes"][6:], **{
            k:agent[k] for k in ("competing_commits","remaining_submissions","recovered")})
        reason = "两个并发请求只提交一次，落后写入被拒，撤销和两次重启保留提交计费及历史"
    equal = json.dumps(actual,sort_keys=True) == json.dumps(expected,sort_keys=True)
    return dict(status="PASSED" if equal else "FAILED",
                reason=reason if equal else "工作区实测结果与验收条件不一致",
                scope="M1 固定合成任务、普通工作区、主机授予一个编辑位置和两次提交",
                reviewer="checks.acceptance.agent_checks + checks.acceptance.controls",
                subject="isolated local review process", data_class="synthetic", policy=agent["workspace"],
                trust="信任本机 Python 审计事件及 SQLite 读回，不覆盖进程外行为或多主体委托",
                command=COMMAND + {migration.TASK_FIX:" --task-repair",
                                   migration.CLIENT_FIX:" --client-repair"}.get(source["commit"],""),
                tests=source["safety"][key]["tests"], timestamp=agent["timestamp"], cpu_ns=agent["cpu_ns"],
                expected=expected, actual=actual, evidence="agent", effects=effects,
                invalidation="候选、工作区策略、复核程序或必验记录变化后重新实测",
                redaction="仅保留合成任务标识、诊断码、事件种类与计数。状态库在子进程退出后清理")


def independent(*, task_repair=False, client_repair=False):
    """Reproduce both controls without waiting for, or replacing, the full regression."""
    from . import agent_checks, candidate
    commit = migration.select(task_repair,client_repair)
    with candidate.checkout(commit) as root:
        script = """
import sys, json
sys.path.insert(0, '.')
from checks import m1
version, registry, _ = m1.prepare(sys.argv[1])
names = {k:registry['safety'][k] for k in ('S11','S15')}
result = m1.collect(version, sorted({t for ts in names.values() for t in ts}), 'portable')
print(json.dumps(dict(version=version,names=names,result=result)))
"""
        child = subprocess.run([sys.executable,"-I","-B","-X","utf8","-c",script,migration.PINS[commit]],
                               cwd=root,capture_output=True,timeout=240,check=True)
        captured = json.loads(child.stdout)
        suite = captured["result"]
        source = {"commit":commit, "safety":{k:dict(tests=v) for k,v in captured["names"].items()}}
        tests = {t for group in captured["names"].values() for t in group}
        require(all(captured["names"].values()) and suite["status"] == "observed"
                and suite["ran"] == len(tests) and suite["tests"] == dict.fromkeys(tests,"passed"),
                "incomplete S11/S15 tests")
        agent = agent_checks.run(root)
        task_cli = privacy.run(root)
    controls = {k:assess(k,agent,source) for k in ("S11","S15")}
    return dict(schema="orproof.workspace-control.v2", commit=commit, version=captured["version"],
                task_privacy=task_cli, task_failures=privacy.failures(task_cli),
                checker=candidate.checker_digest(),
                suite=suite, agent=agent, controls=controls, milestone="M1", acceptance="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    versions = parser.add_mutually_exclusive_group()
    versions.add_argument("--task-repair", action="store_true")
    versions.add_argument("--client-repair", action="store_true")
    args = parser.parse_args()
    row = independent(task_repair=args.task_repair,client_repair=args.client_repair)
    raw = (json.dumps(row,sort_keys=True,ensure_ascii=False,indent=2)+"\n").encode("utf8")
    if args.output:
        with args.output.open("xb") as file:
            file.write(raw)
        print(json.dumps(dict(commit=row["commit"], sha256=sha256(raw).hexdigest(),
                              controls={k:v["status"] for k,v in row["controls"].items()},
                              task_failures=row["task_failures"], acceptance="open")))
    else:
        sys.stdout.buffer.write(raw)
    return int(bool(row["task_failures"]) or any(row["agent"]["leaks"].values()) or
               any(r["status"]!="PASSED" for r in row["controls"].values()))


if __name__ == "__main__":
    sys.exit(main())
