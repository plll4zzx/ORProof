"""Observe registered M1 workers and a split JSON client in an isolated frozen export."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def exercise():
    from core.math import Diagnostic, identity
    from tests.test_portfolio import request, trial

    def reject(req, row):
        try:
            trial(req, saved=row)
        except Diagnostic as error:
            return error.code
        raise ValueError("accepted altered observation")

    runs = {}
    for name in ("repair1","repair2"):
        req = request(case=name)
        row = trial(req)
        if trial(req,saved=row)!=row:
            raise ValueError("replay mismatch")
        runs[name] = row
    forged = deepcopy(row)
    forged["worker"]["state"]["report"]["ledger"]["events"][-1]["payload"]["evidence"]["flow"][0] -= 1
    forged["digest"] = identity("trial.v1",[row["task"],forged["worker"]])
    denied = [reject(req,forged), reject(req,runs["repair1"])]
    stops = []
    for change,cancel in ((dict(wall_ms=1,reserve_ms=0),None),(dict(memory_bytes=1),None),
                          ({},iter([False,True]).__next__)):
        req = request(**change)
        result = trial(req,cancelled=cancel)
        summary = result["summary"]
        stops.append([summary["stop"], summary["point"], summary["release"], trial(req,saved=result)==result])
    return dict(runs=runs,denied=denied,stops=stops)


def split():
    from examples.agent import repair
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"state.sqlite"
        with repair.session(path) as send:
            first = repair.prepare(send)
        paused = first["paused"]
        with repair.session(path) as send:
            history = send("history")
            ticket = paused["ticket"]
            def rejected(t):
                try:
                    send("resume",cursor=history["cursor"],ticket=t)
                except repair.Blocked as error:
                    return str(error)
                raise ValueError("accepted invalid continuation")
            denied = [rejected(dict(ticket,limits={})),rejected(dict(ticket,task="other"))]
            after = repair.finish(send,ticket)["after"]
            denied.append(rejected(ticket))
            final = send("history")
    def select(row):
        return {k:row[k] for k in ("revision","task","program","limits","mode","status","index",
                                   "resumed_from","ticket","pending","cases","trust","proof","resources")}
    return dict(paused=select(paused),after=select(after),cold=after["audit"]["cold"],
                differences=after["audit"]["differences"],denied=denied,
                workspace=history["workspace"],indices=[c["index"] for c in final["result"]["checks"]])


if __name__=="__main__":
    root = Path.cwd()
    sys.path.insert(0,str(root))
    from checks import m1
    pin = sys.argv[1]
    version,_,_ = m1.prepare(pin)
    script = Path(__file__).resolve().with_name("criteria_tests.py")
    def run(*args):
        return subprocess.run(args,check=True,stdout=subprocess.PIPE,timeout=1800).stdout
    tests = json.loads(run(sys.executable,"-I","-B","-X","utf8",str(script),pin,"R34","P5-06","Q01","Q03"))
    data = dict(version=version,registered=tests,allocation=exercise(),repair=split(),
                lean=run("lean","--version").decode().strip(),
                sources={p.name:sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
                         for p in (Path(__file__),script)})
    if m1.prepare(pin)[0]!=version:
        raise ValueError("candidate changed during run")
    print(json.dumps(data,sort_keys=True,indent=2))
