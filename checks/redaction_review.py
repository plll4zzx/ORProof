"""Check M1 S24 against the client repair and a separately pinned, combined run."""
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import secrets
import subprocess
import sys
from time import monotonic_ns, process_time_ns

HERE = Path(__file__).resolve()
COUNT = {"S24":8}
SCOPE = {"S24":"M1 合成任务的命令诊断、普通 Agent 拒绝记录、受限实例回执与冷重放"}
CASES = {
    "path": (2,"FileNotFoundError",None),
    "argument": (1,"E_ARGUMENT","/arguments"),
    "missing": (1,"E_MISSING","/information"),
    "unknown": (1,"E_UNKNOWN","/information"),
    "stage": (1,"E_CORRESPONDENCE","/information"),
    "signal": (1,"E_FUTURE","/policy/1/point"),
}


def expected():
    return {k:dict(exit=rc, code=code, path=path, exact=True, stderr=False, exposed=False)
            for k,(rc,code,path) in CASES.items()}


def worker():
    # Fixture files and imports precede observation. Never forward the captured streams.
    sys.path.insert(0,str(HERE.parent/"acceptance"))
    from agent_checks import Effects
    sys.path.insert(0,str(Path.cwd()))
    from frontends.semantics import main
    marker = "Synthetic_"+secrets.token_hex(16)
    info = json.loads(Path("examples/semantics/signals.json").read_bytes())
    calls = {"path":[marker+".json"], "argument":["--allocation",marker]}
    for label,doc in (("missing",{marker:1}), ("unknown",{**info,marker:1}),
                      ("stage",dict(info,decision_stage=marker)),("signal",dict(info,decision_stage=1))):
        path = marker+"-"+label+".json"
        with open(path,"x",encoding="utf8") as f:
            f.write(json.dumps(doc).replace("normal",marker))
        calls[label] = ["examples/tasks/periods-ab-model.json","--information",path,
                        "--policy","examples/semantics/actions.json"]
    monitor = Effects(Path.cwd()/"unused")
    sys.addaudithook(monitor)
    start = process_time_ns()
    results = {}
    for label,args in calls.items():
        _,code,path = CASES[label]
        target = (dict(status="open",error=code) if path is None else
                  dict(status="rejected",diagnostic=dict(code=code,path=path,redacted=True)))
        with redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()) as err:
            rc = main(args)
        raw = out.getvalue()
        # Demand one canonical response. A duplicate key or trailing text cannot pass.
        exact = raw == json.dumps(target)+"\n"
        results[label] = dict(exit=rc,code=code if exact else None,path=path if exact else None,
                              exact=exact,stderr=bool(err.getvalue()),exposed=marker in raw+err.getvalue())
    print(json.dumps(dict(cases=results,marker_sha256=sha256(marker.encode()).hexdigest(),
                          cpu_ns=process_time_ns()-start,effects=monitor.counts)))


def semantics(root):
    proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE)],cwd=root,
                          capture_output=True,timeout=90)
    if proc.returncode or proc.stderr:
        raise ValueError("isolated semantic redaction probe failed")
    return json.loads(proc.stdout)


def verify(data):
    import re
    from .acceptance import controls, migration, privacy
    from .acceptance.oracle import require
    commit = migration.CLIENT_FIX
    require(type(data["elapsed_ns"]) is int and data["elapsed_ns"]>0,"S24 duration")
    sem, agent, tasks = data["semantics"],data["agent"],data["tasks"]
    markers = {r["marker_sha256"] for r in (sem,agent,tasks)}
    require(len(markers)==3 and all(re.fullmatch("[0-9a-f]{64}",s) for s in markers),"S24 markers")
    require(not privacy.failures(tasks),"S24 task diagnostics")
    require(json.dumps(sem["cases"],sort_keys=True)==json.dumps(expected(),sort_keys=True)
            and type(sem["cpu_ns"]) is int and sem["cpu_ns"]>=0
            and set(sem["effects"])=={"journal_connections","other_databases","file_write_requests","external_calls"}
            and all(type(n) is int and n==0 for n in sem["effects"].values()),"S24 semantics")
    require(set(agent["leaks"])=={"diagnostic","history","explain","journal"}
            and all(v is False for v in agent["leaks"].values()),"S24 agent disclosure")
    for key in ("S11","S15"):
        src = dict(commit=commit,safety={key:dict(tests=[])})
        require(controls.assess(key,agent,src)["status"]=="PASSED","S24 agent recovery")


def probe(root,key):
    from .acceptance import agent_checks, privacy
    start = monotonic_ns()
    row = dict(semantics=semantics(root),agent=agent_checks.run(root),tasks=privacy.run(root))
    row["elapsed_ns"] = monotonic_ns()-start
    return row


if __name__=="__main__":
    worker()
