"""Exercise the M1 journal with real S35 tests and a deliberate baseline rejection."""
import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import process_time_ns

HERE = Path(__file__).resolve()
COMMAND = "python -B -X utf8 -m checks.audit_review"
ROLE = "orproof.m1.synthetic.audit.operator.v1"
ACTOR = sha256(ROLE.encode()).hexdigest()
SCHEMA = "orproof.regression-audit.v1"
PROBE = "tests.rejected_baseline"
MODULES = ("tests.test_preflight","tests.test_regression_audit")
SCOPE = "M1 本地模块化回归日志、独立保管的运行主体与执行摘要。受控失败不替代全量回归"
WRONG = "0"*64
MUTATIONS = ("wrong_actor","no_head","wrong_head","missing_failure","swapped","appended",
             "edited","unfinished","after_failure","substitute_report","promote_aborted")


def require(ok, step):
    if not ok:
        raise ValueError("audit review: "+step)


def digest(data):
    return sha256(data).hexdigest()


def checker():
    return digest(b"\0".join(p.read_bytes().replace(b"\r\n",b"\n")
                              for p in (HERE,HERE.parent/"acceptance"/"agent_checks.py")))


class RuntimeCalls:
    """Distinguish Python's Windows version query from arbitrary child processes."""
    def __init__(self):
        self.queries = []

    def __call__(self, event, args):
        if event != "subprocess.Popen" or sys.platform != "win32":
            return
        import platform
        routine = getattr(platform, "_syscmd_ver", None)
        frame = sys._getframe(1)
        while frame and frame.f_globals.get("__name__") == "subprocess":
            frame = frame.f_back
        if not frame or frame.f_code is not getattr(routine, "__code__", None):
            return
        shell = Path(os.environ["SystemRoot"])/"System32"/"cmd.exe"
        if (args[0] is None and args[1].casefold()==(str(shell)+' /c "ver"').casefold()
                and args[2] is None and args[3] is None):
            self.queries.append("platform._syscmd_ver:ver")


def write_trial(folder, pin):
    from checks import audit_log, freeze, m1, regression
    version, registry, _ = m1.prepare(pin)
    names = registry["safety"]["S35"]
    observed = {}
    with audit_log.Journal(folder/"events",ACTOR) as log:
        log.record("begin","regression",log.binding)
        log.record("scope","regression",dict(version=version,tests=names))
        for module in MODULES:
            cases = [t for t in names if t.startswith(module+".")]
            log.record("start",module,cases)
            suite = m1.collect(version,cases,"portable")
            observed.update(m1.check_run(version,cases,"portable",suite,m1.identity(m1.RUN,suite)))
            require(suite["status"]=="observed","registered tests")
            log.record("ok",module,suite["tests"])
        require(set(observed)==set(names) and len(names)==8,"S35 test set")
        log.record("start",PROBE,dict(expect=WRONG))
        try:
            freeze.verify(expect=WRONG)
        except ValueError as error:
            require("freeze baseline" in str(error),"unexpected baseline failure")
        else:
            raise ValueError("replacement baseline accepted")
        log.record("failed",PROBE,dict(reason="baseline"))
        report = dict(schema="orproof.audit-trial.v1",status="failed",version=version,
                      audit=log.binding,tests=observed,errors=["baseline"],acceptance="open")
        log.record("aborted","regression",report)
        pin = regression.save(folder/"report",report)
    blocked = False
    try:
        with audit_log.Journal(folder/"events",ACTOR):
            pass
    except FileExistsError:
        blocked = True
    require(blocked,"journal reused")
    return dict(sha256=pin,head=log.head,run=log.binding["run"],exclusive=blocked)


def encode(value):
    return json.dumps(value,sort_keys=True,ensure_ascii=True,separators=(",",":"),allow_nan=False).encode()


def reference(version, names, run):
    # Independent implementation from the wire contract. No candidate imports or
    # reads from the journal, including when computing the expected end point.
    def identity(tag, value):
        return digest(encode(["orproof.math.v1",SCHEMA+tag,value]))
    require(len(run)==32 and all(c in "0123456789abcdef" for c in run),"run id")
    # regression.save uses insertion order. The review JSON is sorted independently.
    order = ("baseline","inventory","docs","criteria","toolchain")
    require(set(version)==set(order),"version inventory")
    version = {k:version[k] for k in order}
    binding = dict(schema=SCHEMA,runner=ACTOR,run=run)
    report = dict(schema="orproof.audit-trial.v1",status="failed",version=version,
                  audit=binding,tests=dict.fromkeys(names,"passed"),errors=["baseline"],acceptance="open")
    sequence = [("begin","regression",binding),("scope","regression",dict(version=version,tests=names))]
    for unit in MODULES:
        cases = [n for n in names if n.startswith(unit+".")]
        sequence.extend([("start",unit,cases),("ok",unit,dict.fromkeys(cases,"passed"))])
    sequence.extend([("start",PROBE,dict(expect=WRONG)),("failed",PROBE,dict(reason="baseline")),
                     ("aborted","regression",report)])
    head = identity(".root",binding)
    lines = []
    for index,(action,unit,data) in enumerate(sequence,1):
        rec = dict(sequence=index,previous=head,action=action,unit=unit,evidence=identity(".evidence",data))
        if index==1:
            rec["binding"] = binding
        head = identity("",rec)
        lines.append(encode(dict(rec,head=head))+b"\n")
    return head, lines, report


def prepare_attacks(folder, lines, report):
    for label, seq in {
            "missing_failure":lines[:7]+lines[8:], "swapped":lines[:2]+lines[4:6]+lines[2:4]+lines[6:],
            "appended":lines+lines[-1:], "unfinished":lines[:7], "after_failure":lines[:8],
            "edited":lines[:3]+[lines[3].replace(b'"ok"',b'"failed"')]+lines[4:]}.items():
        with (folder/label).open("xb") as f:
            f.write(b"".join(seq))
    with (folder/"substitute_report").open("xb") as f:
        f.write(encode(dict(report,errors=[])))


def replay_trial(folder, anchors):
    from checks import audit_log
    from checks.trace import Invalid
    from core.math import Diagnostic
    log = folder/"events"
    head = anchors["head"]
    result = audit_log.review(log,head,ACTOR)
    report = (folder/"report").read_bytes()
    require(digest(report)==anchors["sha256"],"report")
    denials = []
    for label in MUTATIONS:
        try:
            if label=="promote_aborted":
                audit_log.verify(json.loads(report),log,head)
            elif label=="substitute_report":
                if digest((folder/label).read_bytes())!=anchors["sha256"]:
                    denials.append(label)
                continue
            else:
                path = log if label in ("wrong_actor","no_head","wrong_head") else folder/label
                # Even an exact external checkpoint of the partial prefix cannot authorize completion.
                pin = dict(no_head=None,wrong_head=WRONG,unfinished=anchors["started"],
                           after_failure=anchors["failed"]).get(label,head)
                audit_log.review(path,pin,WRONG if label=="wrong_actor" else ACTOR)
        except (Invalid,Diagnostic):
            denials.append(label)
    return dict(result=result,rejected=denials)


def child(mode, folder, arg, commit):
    from .acceptance import candidate
    with candidate.checkout(commit) as root:
        cmd = [sys.executable,"-I","-B","-X","utf8",str(HERE),mode,str(folder),json.dumps(arg)]
        proc = subprocess.run(cmd,cwd=root,capture_output=True,timeout=420)
        require(proc.returncode==0 and not proc.stderr,mode+" isolated check failed")
        return json.loads(proc.stdout)


def snapshot(folder):
    return {p.name:digest(p.read_bytes()) for p in folder.iterdir()}


def expected():
    return dict(status="intact",outcome="aborted",events=9,failed=[PROBE],interrupted=None,
                last_finished=PROBE,acceptance="open")


def verify(record,version,names,*,client_repair=False):
    from .acceptance import migration
    commit = migration.CLIENT_FIX if client_repair else migration.TASK_FIX
    permitted = {checker()}
    if not client_repair:
        # Historical audit reader at 7e6e233, limited to its original candidate.
        permitted.add("62554edc48fd797d6a15fbd0a52813689243e0b521bfc6bb3c36b6ecd5971491")
    command = COMMAND+(" --client-repair" if client_repair else "")
    require(record["schema"]=="orproof.audit-review.v1" and record["milestone"]=="M1"
            and record["commit"]==commit and record["version"]==version and
            version["baseline"]==migration.PINS[commit] and record["checker"] in permitted
            and record["actor"]==ACTOR and record["command"]==command and record["scope"]==SCOPE
            and record["acceptance"]=="open" and record["control"]=="S35"
            and datetime.fromisoformat(record["timestamp"]).tzinfo is not None,"scope")
    anchors = record["anchors"]
    head, lines, report = reference(version,names,anchors["run"])
    require(anchors["exclusive"] is True and anchors["head"]==head and
            anchors["sha256"]==digest((json.dumps(report,indent=2)+"\n").encode()) and
            record["journal"]==[json.loads(raw) for raw in lines] and
            encode(record["report"])==encode(report),"independent reconstruction")
    require(encode(expected())==encode(record["replay"]["result"]) and
            list(MUTATIONS)==record["replay"]["rejected"],"negative coverage")
    for phase in ("writer","reader"):
        metrics = record[phase]
        counts = metrics["effects"]
        require(type(metrics["cpu_ns"]) is int and metrics["cpu_ns"]>=0 and
                set(counts)=={"journal_connections","other_databases","external_calls","file_write_requests"}
                and all(type(v) is int and v>=0 for v in counts.values()) and
                counts["journal_connections"]==counts["other_databases"]==0,
                "unexpected effects")
        calls = metrics["runtime_queries"]
        require(type(calls) is list and counts["external_calls"]==len(calls)
                and calls==["platform._syscmd_ver:ver"]*len(calls)
                and len(calls)<=(2 if phase=="writer" and metrics["platform"]=="win32" else 0),
                "unexpected process or network call")
    require(record["reader"]["effects"]["file_write_requests"]==0 and
            record["writer"]["effects"]["file_write_requests"]>0 and
            record["published"]=={"report":anchors["sha256"],"events":digest(b"".join(lines))}
            and record["unchanged"] is True,"writes")
    return True


def collect(*,client_repair=False):
    from .acceptance import migration
    commit = migration.CLIENT_FIX if client_repair else migration.TASK_FIX
    names = json.loads(migration._read(commit)["checks/m1.json"])["safety"]["S35"]
    stamp = datetime.now(timezone.utc).isoformat()
    with TemporaryDirectory() as tmp:
        home = Path(tmp)
        anchors, writer = child("write",home,migration.PINS[commit],commit)
        published = snapshot(home)
        require(set(published)=={"report","events"} and published["report"]==anchors["sha256"],"output set")
        report = json.loads((home/"report").read_bytes())
        version = report["version"]
        head, lines, trial = reference(version,names,anchors["run"])
        require((home/"events").read_bytes()==b"".join(lines) and head==anchors["head"] and
                report==trial,"trial does not agree with independent reference")
        prepare_attacks(home,lines,trial)
        before = snapshot(home)
        replay, reader = child("read",home,dict(anchors,started=json.loads(lines[6])["head"],
                                               failed=json.loads(lines[7])["head"]),commit)
        unchanged = before==snapshot(home)
    record = dict(schema="orproof.audit-review.v1",milestone="M1",control="S35",commit=commit,
                  version=version,actor=ACTOR,scope=SCOPE,checker=checker(),timestamp=stamp,
                  command=COMMAND+(" --client-repair" if client_repair else ""),
                  anchors=anchors,published=published,report=report,journal=[json.loads(raw) for raw in lines],
                  writer=writer,reader=reader,unchanged=unchanged,replay=replay,acceptance="open")
    verify(record,version,names,client_repair=client_repair)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--client-repair",action="store_true")
    args = parser.parse_args()
    row = collect(client_repair=args.client_repair)
    raw = (json.dumps(row,sort_keys=True,indent=2,allow_nan=False)+"\n").encode()
    with args.output.open("xb") as f:
        f.write(raw)
    print(json.dumps(dict(commit=row["commit"],sha256=digest(raw),S35="PASSED",
                          trial=row["replay"]["result"]["outcome"],acceptance="open")))


if __name__=="__main__":
    if __package__:
        sys.exit(main())
    sys.path.insert(0,str(HERE.parent/"acceptance"))
    from agent_checks import Effects
    sys.path[0] = str(Path.cwd())
    mode, path, arg = sys.argv[1:]
    watch = Effects(Path.cwd()/"unused.sqlite")
    queries = RuntimeCalls()
    sys.addaudithook(watch)
    sys.addaudithook(queries)
    start = process_time_ns()
    result = {"write":write_trial,"read":replay_trial}[mode](Path(path),json.loads(arg))
    print(json.dumps([result,dict(effects=watch.counts,cpu_ns=process_time_ns()-start,
                                  platform=sys.platform,runtime_queries=queries.queries)]))
