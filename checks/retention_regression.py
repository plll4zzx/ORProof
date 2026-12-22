"""Recheck the failed M1 regression and six separate Linux retries without merging their outcomes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from . import audit_log, retention_candidate as rc, worker_review
from .acceptance import decision
from .acceptance.oracle import identity, require
from .layer_review import same, write

RUNNER = "3c7edc671f6796d3930f17a1d3b3c9bbe68193d93191196847b1596967c10f18"
ARCHIVE = "16615d8fb2ec028919f75a241a6a0100d1cc05c2db18b57af684f750fc8d64d1"
RETRY = "34f44f88978b9131896557c83ba30e9aa140b15d541044fbdcba94c09e52f18b"
HEAD = "a2301677e0d6df5a7a1f1e3e01ec8b88175ebabd8cb9db56f41e403d2ba1283a"
REPORT = "62e7644dd45ca5470c9beccd8e9a7565a7ba5cb6f06b2796fe048595c311a84b"
SUMMARY = "6f29046f26d111ab84c3adc1fa5c9995da4b3174be257920cab6eec1b1ba3b41"
MODULES = ["tests.test_"+s for s in "agent_research gap_ablation portfolio recheck repair revocation".split()]


def check_log(events,head):
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"events.jsonl"
        path.write_bytes(b"".join(json.dumps(e,sort_keys=True,separators=(",",":")).encode("ascii")+b"\n"
                                  for e in events))
        return audit_log.review(path,head,RUNNER)


def project(path,sha,head):
    report = decision._read(path,sha)
    same([report["status"],report["audit"]["runner"],report["freeze"]["baseline"],
          report["freeze"]["current"],report["freeze"]["status"]],
         ["failed",RUNNER,rc.PIN,rc.VERSION["inventory"],"unchanged"],"failed regression scope")
    require(report["errors"] and "running_module" not in report,"unfinished regression")
    journal = path.with_name("events.jsonl")
    audit_log.review(journal,head,RUNNER)
    events = [json.loads(line) for line in journal.read_bytes().splitlines()]
    same(events[1]["evidence"],identity(audit_log.SCHEMA+".evidence",audit_log._scope(report)),"initial scope")
    same([events[-1]["head"],events[-1]["action"],events[-1]["evidence"]],
         [head,"aborted",identity(audit_log.SCHEMA+".evidence",report)],"final report binding")
    missing = {}
    suites = {}
    for name,result in report["suites"].items():
        require(not any(result[k] for k in ("skipped","unexpected","expected_failures")),"unexpected outcome")
        passed = set(result["passed"])
        same(len(passed),len(result["passed"]),"duplicate success")
        suites[name] = [result["ran"],len(passed)]
        if name=="main":
            inventory = {case for cases in report["discovered"].values() for case in cases}
            require(passed<=inventory,"undiscovered case")
            for unit,cases in report["discovered"].items():
                absent = sorted(set(cases)-passed)
                if absent:
                    missing[unit] = absent
        else:
            require(not result["errors"],name)
    return dict(commit=rc.COMMIT,version=rc.VERSION,status=report["status"],acceptance="open",
                sha256=sha,head=head,runner=RUNNER,events=events,platform=report["platform"],python=report["python"],
                suites=suites,missing=missing,differences={k:v["differences"] for k,v in report["reports"].items()})


def discovery(root):
    command = [sys.executable,"-B","-I","-X","utf8","checks/suite.py","tests","test*.py","--inventory"]
    output = subprocess.check_output(command,cwd=root,timeout=120)
    return json.loads(output,object_pairs_hook=decision._unique)


def retry(inventory,record):
    same([record["version"],record["archive"],record["runtime"],record["acceptance"]],
         [rc.VERSION,ARCHIVE,["Linux","aarch64","3.12.3",worker_review.LEAN],"open"],"Linux binding")
    same(sorted(record["modules"]),sorted(MODULES),"retry modules")
    total = 0
    for name in MODULES:
        cases = inventory[name]
        same(record["modules"][name],dict(ran=len(cases),passed=cases,errors=[],skipped=[],
                                          unexpected=[],expected_failures=[]),"Linux rerun "+name)
        total += len(cases)
    return total


def verify_summary(record,inventory,events):
    same([record["commit"],record["version"],record["runner"],record["status"],record["acceptance"]],
         [rc.COMMIT,rc.VERSION,RUNNER,"failed","open"],"regression binding")
    count = sum(map(len,inventory.values()))
    same([len(inventory),count],[102,844],"full discovery")
    missing = record["missing"]
    shortfall = 0
    for i,(module,cases) in enumerate(inventory.items()):
        start,finish = events[2+i*2:4+i*2]
        same([start["unit"],start["action"],start["evidence"],finish["unit"]],
             [module,"start",identity(audit_log.SCHEMA+".evidence",cases),module],"module inventory")
        if module in missing:
            absent = missing[module]
            require(absent and sorted(set(absent))==absent and set(absent)<=set(cases),"missing case")
            same(finish["action"],"failed","retained failure")
            shortfall += len(absent)
        else:
            row = dict(ran=len(cases),passed=cases,skipped=[],errors=[],unexpected=[],expected_failures=[])
            same([finish["action"],finish["evidence"]],
                 ["ok",identity(audit_log.SCHEMA+".evidence",[0,row])],"successful module")
    same(sorted(missing),sorted(MODULES+["tests.test_branch_bound","tests.test_p7_jsp_replay"]),"failed modules")
    same(shortfall,47,"all unsuccessful cases")
    same(record["suites"],dict(main=[833,count-shortfall],legacy=[52,52],f0=[6,6]),"observed totals")
    same(record["differences"],dict(prefix=["toolchain"],broken=["toolchain"]),"F0 fields")
    retry_cases = sum(len(missing[name]) for name in MODULES)
    return dict(discovered=count+58,passed=count-shortfall+58,missing=shortfall,
                also_passed_on_linux=retry_cases,other_missing=shortfall-retry_cases)


def affected(root,missing):
    """Use the candidate's trace and package criteria, including overlaps."""
    script = """
import json,sys
sys.path.insert(0,'.')
from checks import m1
version,_,_ = m1.prepare(sys.argv[1])
items = {**m1.trace.audit(require_current=True)["items"],**m1.packages.check([],True)["evidence"]}
print(json.dumps({k:v["tests"] for k,v in items.items()}))
"""
    proc = subprocess.check_output([sys.executable,"-B","-I","-X","utf8","-c",script,rc.PIN],
                                   cwd=root,timeout=90)
    roster = json.loads(proc,object_pairs_hook=decision._unique)
    same(len(roster),90,"requirements and packages")
    gaps = {case for cases in missing.values() for case in cases}
    return {k:sorted(gaps.intersection(names)) for k,names in roster.items() if gaps.intersection(names)}


def review(original=None):
    record = decision._read(rc.BASE/"regression.json",SUMMARY)
    same([record["head"],record["sha256"]],[HEAD,REPORT],"audit pins")
    events = record["events"]
    audit = check_log(events,HEAD)
    same([audit["outcome"],audit["interrupted"],audit["last_finished"],audit["events"]],
         ["aborted",None,"receipt.broken",215],"failed run")
    same(sorted(audit["failed"]),sorted([*record["missing"],"receipt.prefix","receipt.broken"]),"failures")
    if original is not None:
        same(project(original,REPORT,HEAD),record,"private report projection")
    with rc.checkout() as (root,_):
        inventory = discovery(root)
        result = verify_summary(record,inventory,events)
        gaps = affected(root,record["missing"])
        count = retry(inventory,decision._read(rc.BASE/"retry.json",RETRY))
    return dict(commit=rc.COMMIT,status="failed",acceptance="open",audit=audit,summary=result,
                affected=gaps,rerun=count,private_checked=original is not None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original",type=Path,help="private report, only on the original host")
    parser.add_argument("--review",type=Path,required=True)
    args = parser.parse_args()
    result = review(args.original)
    print(json.dumps(dict(status=result["status"],summary=result["summary"],sha256=write(args.review,result))))
    return 1


if __name__=="__main__":
    sys.exit(main())
