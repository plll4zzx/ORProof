"""S11, S15 and Q02 on the retention candidate. Retain strict receipt failures."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from . import retention_candidate as rc
from .acceptance import agent_checks, controls, decision
from .acceptance.oracle import identity, require
from .layer_review import same, write

WINDOWS = "3.9.12 (main, Apr  4 2022, 05:22:27) [MSC v.1916 64 bit (AMD64)]"
PROBE = """
import sys,json
sys.path.insert(0,'.')
from core.agent import Workspace
from core.math import load
from frontends.analysis import inputs
from library.schedule_search import schedule_space
from pathlib import Path
from checks import m1
ex = Path("examples")
task,_ = inputs(ex/"two_machines.json",ex/"analysis/b01.json",ex/"analysis/offline.json",[ex/"analysis/bad_order.json"])
space = schedule_space(task,load(ex/"program/greedy.json"))
w = Workspace(space,writable=["preference"],submissions=2,revisions=4)
version,registry,_ = m1.prepare(sys.argv[1])
names = {k:registry['safety'][k] for k in ('S11','S15')}
names['Q02'] = m1.trace.audit(require_current=True)['items']['Q02']['tests']
suite = m1.collect(version,sorted({t for ts in names.values() for t in ts}),"portable")
print(json.dumps(dict(manifest=w.handle(dict(schema="orproof.agent.v1",op="inspect"))["result"]["manifest"],
                      groups=names,result=suite)))
"""


def acquire(root):
    proc = subprocess.run([sys.executable,"-I","-B","-X","utf8","-c",PROBE,rc.PIN],
                          cwd=root,capture_output=True,timeout=300)
    require(not proc.returncode and not proc.stderr,"workspace and trace observations")
    data = json.loads(proc.stdout,object_pairs_hook=decision._unique)
    return dict(data,commit=rc.COMMIT,agent=agent_checks.run(root),python=sys.version,
                engine=sys.implementation.name,acceptance="open")


def runtime(root,version):
    files = [root/"core/__init__.py"]
    for name in ("program","math","problem","search","analysis","contracts"):
        files.extend(sorted((root/"core"/name).glob("*.py")))
    sources = {p.relative_to(root/"core").as_posix():decision.digest(p.read_bytes()) for p in files}
    require(len(sources)==34,"interpreter inventory")
    return identity("python-interpreter.v1",dict(engine="cpython",version=version,sources=sources))


def verify(root,record,groups):
    same([record["commit"],record["engine"],record["acceptance"]],[rc.COMMIT,"cpython","open"],"candidate")
    same(record["groups"],groups,"case roster")
    suite = record["result"]
    cases = {case for group in groups.values() for case in group}
    same([suite["version"],suite["schema"],suite["suite"],suite["acceptance"]],
         [rc.VERSION,"orproof.m1-run.v1","portable","open"],"case version")
    same(sorted(suite["tests"]),sorted(cases),"all registered cases")
    same(suite["runtime"]["python"],record["python"].split()[0],"runtime")
    same(suite["ran"],sum(v!="not_run" for v in suite["tests"].values()),"denominator")
    m,agent = record["manifest"],record["agent"]
    current = runtime(root,record["python"])
    same(m["interpreter"],current,"current interpreter")
    same(agent["workspace"],identity("agent-workspace.v1",m),"current workspace")
    same(agent["leaks"],dict.fromkeys(["diagnostic","history","explain","journal"],False),"leak")
    # This is only an identity check. Never submit the derived Windows identifier as an observation.
    historical = identity("agent-workspace.v1",dict(m,interpreter=runtime(root,WINDOWS)))
    source = dict(commit=rc.COMMIT,safety={k:dict(tests=v) for k,v in groups.items()})
    status = {}
    for key in ("S11","S15"):
        require(all(suite["tests"][name]=="passed" for name in groups[key]),key+" test")
        result = controls.assess(key,agent,source)
        same(historical,result["expected"]["workspace"],"historical binding")
        same(result["actual"],dict(result["expected"],workspace=agent["workspace"]),key+" policy")
        status[key] = result["status"]
    not_passed = {k:v for k,v in suite["tests"].items() if v!="passed"}
    complete = not not_passed and not suite["incidents"] and suite["ran"]==len(cases)
    same(suite["status"],"observed" if complete else "failed","suite status")
    return dict(commit=rc.COMMIT,acceptance="open",original_controls=status,workspace=agent["workspace"],
                historical=historical,registered=len(cases),ran=suite["ran"],not_passed=not_passed,
                incidents=suite["incidents"],rejected=len(agent["rejected_codes"]),effects=agent["effects"])


RECORD = "f66eaa770c780db17491c712448d21c8aa16f2c5888e8cfcdcaf85a0c49d56fb"


def review(root,groups):
    data = decision._read(rc.BASE/"controls.json",RECORD)
    result = verify(root,data,groups)
    same([result["original_controls"],result["not_passed"],result["incidents"],result["ran"]],
         [dict(S11="FAILED",S15="FAILED"),
          {"tests.test_p7_jsp_replay.JSPReplay.test_real_receipts_from_distinct_revisions":"not_run"},
          ["error"],5],"original failures")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture",type=Path,required=True)
    args = parser.parse_args()
    with rc.checkout() as (root,_):
        data = acquire(root)
        pin = write(args.capture,data)
        result = verify(root,data,data["groups"])
    print(json.dumps(dict(result,sha256=pin)))
    return int(bool(result["incidents"] or result["not_passed"]) or
               any(v!="PASSED" for v in result["original_controls"].values()))


if __name__=="__main__":
    sys.exit(main())
