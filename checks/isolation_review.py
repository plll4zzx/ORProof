"""Review the actual Linux interpreter boundary without starting another Lean worker."""
import json
import os
import stat
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, monotonic_ns

SCOPE = {"S18":"Linux x86-64 本地受限解释器、只读挂载、环境、网络、进程和超时清理"}
COUNT = {"S18":6}

CHILD = """
import json,os,resource,socket,sys
sys.path.insert(0,"/pkg")
from core.isolation import profile
profile(initial=False)
def test(fn):
    try:
        fn()
        return "allowed"
    except OSError:
        return "denied"
result = dict(
    public=open("/allowed","rb").read()==b"scheduled",
    private=test(lambda:open(sys.argv[1],"rb")),
    modify=test(lambda:open("/allowed","ab")),
    create=test(lambda:open("/output","wb")),
    inherited="ORPROOF_PRIVATE_S18" in os.environ,
    network=test(lambda:socket.socket(socket.AF_INET,socket.SOCK_STREAM)),
    spawn=test(lambda:os.posix_spawn("/usr/bin/python3",["python3","-V"],{})),
    proc=test(lambda:open("/proc/self/environ","rb")),
    limits=[resource.getrlimit(n)[0] for n in (resource.RLIMIT_CORE,resource.RLIMIT_NOFILE,
             resource.RLIMIT_CPU,resource.RLIMIT_FSIZE,resource.RLIMIT_AS)])
print(json.dumps(result))
"""


def worker():
    sys.path.insert(0,str(Path.cwd()))
    from core.admission import Denied
    from core.isolation import mount,python_runtime,sandbox
    os.environ["ORPROOF_PRIVATE_S18"] = "synthetic"
    with TemporaryDirectory(dir="/tmp") as tmp:
        public = Path(tmp)/"fixture"
        private = Path(tmp)/"excluded"
        public.write_bytes(b"scheduled")
        private.write_bytes(os.urandom(32))
        mounts = python_runtime()+mount(Path.cwd()/"core","/pkg/core")+mount(public,"/allowed")
        base = ["/usr/bin/python3","-I","-B","-S","-c"]
        counts = dict(external_calls=0,file_write_requests=0,pipe_writers=0)
        def audit(event,args):
            if event in ("subprocess.Popen","socket.connect","socket.sendto","os.system","os.spawn","os.exec"):
                counts["external_calls"]+=1
            elif event in ("os.remove","os.mkdir","os.rename","os.link","os.symlink","os.truncate","os.rmdir") or (
                    event=="open" and args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC)):
                pipe = event=="open" and type(args[0]) is int and stat.S_ISFIFO(os.fstat(args[0]).st_mode)
                counts["pipe_writers" if pipe else "file_write_requests"]+=1
        sys.addaudithook(audit)
        start = monotonic_ns()
        with sandbox(base+[CHILD,str(private)],mounts,monotonic()+20) as pipe:
            pipe.send(b"",final=True)
            actual = json.loads(pipe.receive())
            code = pipe.wait()
        timeout = "completed"
        with sandbox(base+["import time;time.sleep(20)"],mounts,monotonic()+1) as slow:
            slow.send(b"",final=True)
            try:
                slow.receive()
            except Denied as exc:
                timeout = str(exc)
        state = dict(positive=dict(public=actual.pop("public"),exit=code,limits=actual.pop("limits")),
                     negative=actual,independent=dict(timeout=timeout,terminated=slow.proc.poll() is not None,
                                                      unchanged=public.read_bytes()==b"scheduled"))
        # Snapshot counters before fixture cleanup.
        print(json.dumps(dict(result=state,effects=counts,elapsed_ns=monotonic_ns()-start)))


def probe(root,key):
    cmd = ["/usr/bin/python3","-I","-B","-"]
    if os.name=="nt":
        cmd = ["wsl.exe","-d","Ubuntu","--exec",*cmd]
    child = subprocess.run(cmd,input=Path(__file__).read_bytes(),cwd=root,capture_output=True,timeout=90)
    if child.returncode or child.stderr:
        raise ValueError("isolated interpreter review failed")
    return json.loads(child.stdout)


def expected(key):
    return dict(positive=dict(public=True,exit=0,limits=[0,128,120,67108864,6442450944]),
                negative=dict(private="denied",modify="denied",create="denied",inherited=False,
                              network="denied",spawn="denied",proc="denied"),
                independent=dict(timeout="timeout",terminated=True,unchanged=True))


def verify(data):
    from .acceptance.oracle import require
    require(json.dumps(data["result"],sort_keys=True)==json.dumps(expected("S18"),sort_keys=True),
            "S18 isolation boundary")
    require(type(data["elapsed_ns"]) is int and data["elapsed_ns"]>0
            and all(type(n) is int for n in data["effects"].values())
            and data["effects"]==dict(external_calls=2,file_write_requests=0,pipe_writers=2),"S18 effects")


if __name__=="__main__":
    worker()
