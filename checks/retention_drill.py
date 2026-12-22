"""Unprivileged S25 guest. Exercise only the synthetic frozen fixtures, never a live state directory."""
import base64
from datetime import timedelta
from hashlib import sha256
import json
import multiprocessing
import os
from pathlib import Path
import platform
import sys
from tempfile import TemporaryDirectory
import time
from unittest.mock import patch

INTERVAL = 0.20


def require(ok,label):
    if not ok:
        raise ValueError(label)


def monitor(state,stop,channel):
    """No application traffic or instruction from the controller triggers a tick."""
    from core import admission, guard_state
    while not stop.is_set():
        start = time.time_ns()
        try:
            row = guard_state.inspect(state)
        except admission.Denied as exc:
            if str(exc)!="busy":
                raise
            status = "busy"
        else:
            status = row["state"]
        channel.send((start,time.time_ns(),status))
        stop.wait(INTERVAL)


def interrupted(policy,state,channel):
    from tests.retention_linux import host, issue

    def crash(base,*args):
        (base/"objects"/"partial").write_bytes(b"synthetic")
        paths = [p for name in ("data","ticket","objects") for p in (base/name).rglob("*") if p.is_file()]
        snapshot = {p.relative_to(base).as_posix():base64.b64encode(p.read_bytes()).decode() for p in paths}
        channel.send((base.parent.name,base.name,json.dumps(snapshot,sort_keys=True).encode()))
        require(channel.poll(10) and channel.recv()=="saved","backup not acknowledged")
        os._exit(17)

    with patch.object(host,"verify",side_effect=crash):
        issue(policy,state)


def exercise(tmp,state,policy,deadline,ref,ticks,client,channel):
    from core import admission, guard_state
    from tests.retention_linux import host, issue

    history = []
    def tick(predicate):
        until = time.monotonic()+5
        while ticks.poll(max(0,until-time.monotonic())):
            start,end,status = ticks.recv()
            history.append([start,end,status])
            if predicate(start,end,status):
                return history[-1]
        raise ValueError("missed inspection")

    require(channel.poll(5),"staging")
    name,folder,raw = channel.recv()
    scratch = state/name
    journal = state/("copy-"+name.removeprefix("scratch-")+".json")
    def read():
        return json.loads(journal.read_bytes())
    require(read()["state"]=="active" and scratch.is_dir(),"not staged")
    busy = tick(lambda a,b,s:s=="busy")
    require(scratch.is_dir() and client.is_alive(),"live data removed")
    sys.stdout.buffer.write(raw+b"\n")
    sys.stdout.buffer.flush()
    archive,size = sha256(raw).hexdigest(),len(raw)
    del raw
    require(sys.stdin.buffer.readline(7)==b"saved\n","backup")
    released = time.time_ns()
    channel.send("saved")
    client.join(5)
    require(client.exitcode==17,"client interruption")
    exited = time.time_ns()

    def sweep(after,count):
        def done(start,end,status):
            row = read()
            return (status!="busy" and row["restored"]==count and
                    after<=row["cleared_ns"]<=end and start<=row["cleared_ns"])
        event = tick(done)
        row = read()
        require(row["state"]=="interrupted" and not scratch.exists(),"uncleared copy")
        return dict(start=event[0],end=event[1],status=event[2],cleared=row["cleared_ns"],restored=count)

    first = sweep(released,0)
    stop = json.loads((state/"verification.json").read_bytes())
    require(stop["state"]=="running" and stop["reason"]=="pending" and
            stop["incident"]==read()["incident"],"inspection changed stop")
    # Only acknowledge the synthetic incident after observing exit, cleanup and the stop record.
    require(guard_state.withdraw(state,ref)==dict(state="withdrawn",cases=[ref]),"withdrawal")
    guard_state.inspect(state,reset=stop["incident"])
    withdrawn = read()["withdrawn_ns"]
    restored = []
    for count in (1,2):
        if count==2:
            time.sleep(max(0,(deadline-time.time_ns())/1e9+0.05))
        print("restore",flush=True)
        backup = sys.stdin.buffer.readline(size+2)
        require(backup.endswith(b"\n") and sha256(backup[:-1]).hexdigest()==archive,"backup content")
        # Reconstruct outside the state directory. Only original synthetic names can reach this loop.
        tree = tmp/"incoming"
        for key,value in json.loads(backup).items():
            target = tree/folder/key
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(base64.b64decode(value,validate=True))
        del backup,value
        start = time.time_ns()
        tree.rename(scratch)
        event = sweep(start,count)
        with patch.object(host,"snapshot",side_effect=AssertionError("input read")) as reads, \
             patch.object(host,"verify",side_effect=AssertionError("verification")) as calls:
            try:
                issue(policy,state)
            except admission.Denied as exc:
                denied = str(exc)
            else:
                raise ValueError("restored work accepted")
        restored.append(dict(at=start,inspection=event,denied=denied,checked=time.time_ns(),
                             snapshots=reads.call_count,verifications=calls.call_count))
    copies = [json.loads(p.read_bytes()) for p in state.glob("copy-*.json")]
    require(len(copies)==2 and all(row["case"]==ref and row["withdrawn_ns"]==withdrawn for row in copies)
            and not list(state.glob("scratch-*")),"withdrawal history")
    return dict(interval_ms=int(INTERVAL*1000),busy=busy,released=released,deadline=deadline,
                first=first,withdrawn=withdrawn,restores=restored,copies=len(copies),
                ticks=history,exited=exited,
                exit=client.exitcode,archive=archive)


def run(tmp):
    from core import admission
    from tests.retention_linux import host, issue, POLICY
    state = tmp/"state"
    policy = host.read_policy(POLICY)
    start = host.now()
    grant = policy["cases"]["schedule"]
    require(grant["source"]=="synthetic","fixture only")
    grant["from"] = (start-timedelta(seconds=5)).strftime("%Y-%m-%dT%H:%M:%SZ")
    grant["until"] = (start+timedelta(seconds=12)).strftime("%Y-%m-%dT%H:%M:%SZ")
    deadline = int(admission.timestamp(grant["until"]).timestamp())*10**9
    with patch.object(host,"verify",return_value=("proved","1"*64)):
        result = issue(policy,state)
        require(result["publication"]=="withheld","published")
    ctx = multiprocessing.get_context("fork")
    ticks,sender = ctx.Pipe(False)
    channel,worker = ctx.Pipe()
    stop = ctx.Event()
    timer = ctx.Process(target=monitor,args=(state,stop,sender))
    client = ctx.Process(target=interrupted,args=(policy,state,worker))
    timer.start()
    client.start()
    try:
        observed = exercise(tmp,state,policy,deadline,result["case_ref"],ticks,client,channel)
    finally:
        stop.set()
        for child in (client,timer):
            child.join(1)
            if child.is_alive():
                child.terminate()
                child.join(2)
    require(timer.exitcode==0,"inspection failure")
    return observed


if __name__=="__main__":
    require(sys.platform=="linux" and os.geteuid()!=0,"ordinary Linux user only")
    sys.path.insert(0,str(Path.cwd()))
    from checks import m1
    version,_,_ = m1.prepare(sys.argv[1])
    with TemporaryDirectory() as tmp:
        result = run(Path(tmp))
    require(m1.prepare(sys.argv[1])[0]==version,"version drift")
    print(json.dumps(dict(version=version,observed=result,verifier="substituted",acceptance="open",
                          runtime=[platform.system(),platform.machine(),platform.python_version()],
                          collector=sha256(Path(__file__).read_bytes().replace(b"\r\n",b"\n")).hexdigest())))
