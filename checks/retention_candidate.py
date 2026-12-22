"""Review the S25-only M1 candidate without modifying the historical acceptance inspector."""
import argparse
from contextlib import contextmanager
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

if __package__:
    from .acceptance import decision, migration, oracle, replay
    from .acceptance.oracle import require
    from .layer_review import same, write

HERE = Path(__file__).resolve()
COMMIT = "e66ab5050c5b2d12b6f11ae24dc1ca2fbd45ed4b"
TREE = "41f10ac676f7fe5c7fa017ba64d55aba52dc3587"
INVENTORY = "47d916ae10d5e70eab7a233584583ddc8c8136b896e3180c586d253dc3e9643e"
BASE = HERE.parent/"acceptance/evidence"/COMMIT[:7]
PIN = "c9fada7ee0cfd9768b5a5d69497d5c5b2c2c67b44bf9156584b18401652c54cc"
VERSION = dict(baseline=PIN,inventory="ca62b8c677eb89c703e41ca8f5f7154fc62337e9cb22f5e47ea942837d7a85d8",
               docs="6721fb4c2e8d14e7c380446e798b727ef2f22f6fb7d90b4645e1dcb403e9b2a9",
               criteria="2ada457ecf87ce90592f594484501e884e9307bdb3c3fbe2b566a77306c63213",
               toolchain="leanprover/lean4:v4.19.0")
ARCHIVED = "tests/p7/p7-branch-client.lock.json"
EDITS = {"core/admission.py","core/guard_state.py","frontends/guarded.py","tests/test_guarded.py"}
ADDED = {"tests/retention.py","tests/retention_linux.py"}
SUPPORT = {"checks/p7.lock.json","docs/detailed-design.md","docs/development-status.md",
           "docs/guides/commands.md","docs/legacy/README.md","tests/p7/relocation.py",
           "tests/p7/unweighted.py","tests/test_p7_relocation.py",ARCHIVED}
TASKS = "6218f048ad6265cb3a0c0b9153874cc29e87fb4bd2eb8b6f39ce4162d380c095"
BUNDLE = "b7b257cf57eec929d941b06abe0b74eb64e3fdbfe08612c1cd3d064632110baf"
HOST = "441df4c5e971234264c80abdb7828c15c460fee5c663dfa958a6824cc3ea810f"
PORTABLE = "0af00d8cdac8ee3d8aa2da939017476dea120e24aac043509ab913ca7fc14514"
PORTABLE_FILE = "c32868130cdd1d20dc266b450624dea9c5721dd74eab63bc0bafba292b60826d"
WORKERS = "a3bb7cee28daaa6f8d61cca493d726fe449bb76a494911b1a97cf4fb13fa0802"


def git(*args):
    return subprocess.check_output(["git","--no-replace-objects","-c","core.autocrlf=true",*args],
                                   cwd=HERE.parents[1])


def export(commit):
    with ZipFile(BytesIO(git("archive","--format=zip",commit))) as z:
        names = [p.filename for p in z.infolist() if not p.is_dir()]
        require(z.comment.decode()==commit and len(set(names))==len(names),"export identity")
        return {name:z.read(name) for name in names}


def stamp(files):
    return decision.digest(json.dumps(["orproof.freeze.v1",files],sort_keys=True,separators=(",",":")).encode())


def difference(before, after):
    old = migration._lock(migration.CLIENT_FIX,before)
    require(after.get(ARCHIVED)==before["checks/p7.lock.json"],"archived lock")
    changed = {name for name in before if before[name]!=after.get(name)}
    require(before.keys()<=after.keys() and changed==EDITS|(SUPPORT-{ARCHIVED})
            and after.keys()-before.keys()==ADDED|{ARCHIVED},"candidate file set")
    lock = json.loads(after["checks/p7.lock.json"])
    new = lock["files"]
    require(lock["schema"]=="orproof.freeze.v1" and stamp(new)==lock["id"]==PIN,"new baseline")
    require(new.keys()==old.keys()|ADDED and {n for n in old if old[n]!=new[n]}==EDITS,"protected diff")
    digests = {k:decision.digest(v) for k,v in after.items()}
    for name,expected in new.items():
        raw = after[name]
        require(decision.digest(raw if b"\0" in raw else raw.replace(b"\r\n",b"\n"))==expected,name)
    require(stamp(digests)==INVENTORY,"complete exported tree")
    return dict(parent=migration.CLIENT_FIX,previous=migration.PINS[migration.CLIENT_FIX],
                edits={k:[old[k],new[k]] for k in sorted(EDITS)},added={k:new[k] for k in sorted(ADDED)},
                support=sorted(SUPPORT))


@contextmanager
def checkout():
    same(git("show","-s","--format=%T %P",COMMIT).decode().split(),[TREE,migration.CLIENT_FIX],"parent and tree")
    after = export(COMMIT)
    diff = difference(export(migration.CLIENT_FIX),after)
    with TemporaryDirectory(prefix="m1-retention-") as tmp:
        root = Path(tmp)
        for name,raw in after.items():
            p = root/name
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(raw)
        yield root,diff


def verify_host(data):
    probe = decision.digest(HERE.with_name("retention_probe.py").read_bytes().replace(b"\r\n",b"\n"))
    names = ["tests.retention.Retention.test_"+name for name in (
        "crash_reclaims_before_reset_and_late_restore","erase_failure_keeps_stop_record_and_refuses_early_reset",
        "explicit_withdrawal_affects_all_receipts_and_prevents_replay","final_authorization_still_holds_host_lock",
        "inflight_revocation_survives_policy_rollback","interrupted_withdrawal_reaches_every_affected_record",
        "unowned_tree_link_or_corrupt_log_fails_closed","withdrawal_during_final_cleanup")]
    names.extend(["tests.retention_linux.HostInspection.test_deadline_and_backup_restore_without_new_work",
                  "tests.guarded_linux.LinuxGuard.test_guard_state_is_private_and_fail_closed",
                  "tests.guarded_linux.LinuxGuard.test_host_interruption_and_exclusion"])
    impact = dict(calls=0,cleared=True,fields=sorted("case cleared_ns grant incident restored schema state withdrawn_ns".split()),
                  files=0,first="case",permissions=0o600,reads=[1,0],restored="policy",status="withheld",withdrawn=True)
    same(data,dict(schema="orproof.retention-observations.v1",acceptance="open",collector=probe,
                   version=VERSION,runtime=dict(system="Linux",machine="aarch64",python="3.12.3"),
                   tests=dict.fromkeys(names,"passed"),incidents=[],ran=len(names),verifier="substituted",
                   impact=impact),"host observation and scope")
    return dict(ran=len(names),impact=data["impact"],verifier=data["verifier"],acceptance="open")


def verify_tasks(root, rows):
    same(replay.transcript_digest(rows,COMMIT),TASKS,"new transcript")
    return oracle.verify_tasks(root,rows)


def registry():
    """Run only inside the authenticated new checkout."""
    sys.path.insert(0,str(Path.cwd()))
    from checks import m1
    version,criteria,names = m1.prepare(PIN)
    m1.require(version==VERSION,"source or documentation changed")
    received = json.load(sys.stdin)
    tests = m1.check_run(version,names,"portable",received["portable"],PORTABLE)
    m1.require(len(tests)==132 and set(tests.values())=={"passed"},"portable suite")
    native = m1.select(names,"linux")
    m1.require(len(native)==9,"native suite")
    items = {**m1.trace.audit(require_current=True)["items"],**m1.packages.check([],True)["evidence"]}
    groups = {k:items[k]["tests"] for k in received["items"]}
    controls = {k:criteria["safety"][k] for k in ("S11","S15")}
    controls["Q02"] = items["Q02"]["tests"]
    print(json.dumps(dict(tests=len(tests),unverified=native,groups=groups,controls=controls)))


def verify_workers(root, record, roster):
    from . import criteria_tests, worker_review as worker
    same(record["sources"],{"criteria_tests.py":criteria_tests.checker(),
                            worker.PROBE.name:decision.digest(worker.PROBE.read_bytes().replace(b"\r\n",b"\n"))},
         "worker checker")
    same(record["lean"],worker.LEAN,"Linux Lean")
    same(record["version"],VERSION,"worker version")
    same(sorted(roster),sorted(worker.ITEMS),"review scope")
    same(record["registered"]["groups"],roster,"registered worker cases")
    cases = criteria_tests.names(roster)
    result = record["registered"]["result"]
    same(result,dict(schema="orproof.m1-run.v1",suite="portable",acceptance="open",version=VERSION,
                     runtime=dict(system="Linux",machine="aarch64",python="3.12.3"),
                     status="observed",tests=dict.fromkeys(cases,"passed"),ran=len(cases),incidents=[]),
         "worker run")
    return {k:row[0] for k,row in worker.check_workers(root,record).items()}


def review():
    from . import retention_controls
    from .worker_review import ITEMS
    host = verify_host(decision._read(BASE/"retention.json",HOST))
    portable = decision._read(BASE/"portable.json",PORTABLE_FILE)
    workers = decision._read(BASE/"workers.json",WORKERS)
    rows = oracle.pinned_bundle(BASE/"tasks.zip",BUNDLE)
    with checkout() as (root,diff):
        observations = verify_tasks(root,rows)
        proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE)],cwd=root,
                              input=json.dumps(dict(portable=portable,items=ITEMS)).encode(),
                              capture_output=True,timeout=120)
        require(proc.returncode==0 and not proc.stderr,"candidate registry and portable receipt")
        roster = json.loads(proc.stdout,object_pairs_hook=decision._unique)
        policy = retention_controls.review(root,roster["controls"])
        worker_checks = verify_workers(root,workers,roster["groups"])
    return dict(schema="orproof.retention-review.v1",commit=COMMIT,tree=TREE,version=VERSION,
                migration=diff,acceptance="open",tasks=observations,host=host,workers=worker_checks,
                controls=policy,portable=roster["tests"],native_required=roster["unverified"],
                evidence=dict(controls=retention_controls.RECORD,portable=PORTABLE_FILE,host=HOST,workers=WORKERS,archive=BUNDLE,transcript=TASKS))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--review",type=Path)
    action.add_argument("--collect-tasks",type=Path)
    args = parser.parse_args()
    if args.collect_tasks:
        with checkout() as (root,_):
            replay.collect(root,args.collect_tasks)
            rows,pin = replay.transcript(args.collect_tasks,COMMIT)
            tasks = oracle.verify_tasks(root,rows)
        print(json.dumps(dict(commit=COMMIT,transcript=pin,tasks=len(tasks),acceptance="open")))
    else:
        result = review()
        print(json.dumps(dict(commit=COMMIT,acceptance=result["acceptance"],portable=result["portable"],
                              tasks=len(result["tasks"]),sha256=write(args.review,result))))


if __name__=="__main__":
    if __package__:
        main()
    else:
        registry()
