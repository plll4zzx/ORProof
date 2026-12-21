"""Verify S21 on frozen synthetic grants, using Linux directory handles for real reads."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from time import process_time_ns

POLICY = "e7804bcadc1f26f23086a2fc5c654d0256571b4a870157333e89f4008bec650f"
FIELDS = {"schedule":["/n","/p/*"],"pack":["/capacity","/n","/v/*","/w/*"]}
DENIALS = dict(actor="actor",owner="source",source="source",request="request",purpose="purpose",
               grant="purpose",before="window",expired="window",revoked="case",extra="fields",
               duplicate="fields",changed="binding")
SCOPE = {"S21":"M1 合成调度与背包实例的授权、字段清单和输入快照，仅核验用途"}
COUNT = {"S21":2}


def worker():
    sys.path.insert(0,str(Path.cwd()))
    from core import admission
    if sys.platform!="linux":
        raise RuntimeError("Linux required")
    raw = Path("examples/guarded/policy.json").read_bytes().replace(b"\r\n",b"\n")
    policy = json.loads(raw)
    epoch = datetime(2026,1,1,tzinfo=timezone.utc)
    end = datetime(2030,1,1,tzinfo=timezone.utc)
    tick = timedelta(seconds=1)
    rows = {}
    counts = dict(writes=0,external_calls=0,databases=0)
    def monitor(event,args):
        if event=="sqlite3.connect":
            counts["databases"]+=1
        elif event in ("socket.connect","socket.sendto","subprocess.Popen","os.exec","os.spawn","os.system"):
            counts["external_calls"]+=1
        elif event in ("os.remove","os.mkdir","os.rename","os.link","os.symlink","os.truncate","os.rmdir") or (
                event=="open" and args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC)):
            counts["writes"]+=1
    sys.addaudithook(monitor)
    start = process_time_ns()
    for case,fields in FIELDS.items():
        request = dict(schema="orproof.guarded-request.v1",case=case,purpose="verify_instance",
                       operation="run",expect=None)
        grant = policy["cases"][case]
        def check(actor="research",at=epoch,req=request,rights=policy):
            return admission.authorize(rights,actor,req,at)
        def snapshot(**changes):
            return admission.snapshot(Path.cwd(),dict(check(),**changes))
        task,_,files = snapshot()
        instance = json.loads(task)["imports"]["instance"]["path"]
        obj = json.loads(files[instance])
        # Independent field oracle for these two flat integer/vector inputs only.
        observed = sorted("/"+key+("/*" if type(value) is list else "") for key,value in obj.items())
        def denied(call):
            try:
                call()
            except admission.Denied as exc:
                return str(exc) if str(exc) in DENIALS.values() else "other"
            return "accepted"
        def altered(**changes):
            return check(rights=dict(policy,cases={case:dict(grant,**changes)}))
        failures = dict(
            actor=denied(lambda:check(actor="unlisted")),
            owner=denied(lambda:altered(owner="")),
            source=denied(lambda:altered(source="unknown")),
            request=denied(lambda:check(req=dict(request,fields=fields))),
            purpose=denied(lambda:check(req=dict(request,purpose="publish"))),
            grant=denied(lambda:altered(purpose="train")),
            before=denied(lambda:check(at=epoch-tick)),expired=denied(lambda:check(at=end)),
            revoked=denied(lambda:check(rights=dict(policy,cases={}))),
            extra=denied(lambda:snapshot(fields=fields+["/unused"])),
            duplicate=denied(lambda:snapshot(fields=fields+fields[:1])),
            changed=denied(lambda:snapshot(task=dict(grant["task"],sha256="0"*64))))
        for i in range(len(fields)):
            failures["omit"+str(i)] = denied(lambda:snapshot(fields=fields[:i]+fields[i+1:]))
        rows[case] = dict(authorized=check(at=end-tick)==grant,fields=observed,
                          grant=grant["fields"],files=len(files),denials=failures,
                          recovered=snapshot()[2]==files)
    print(json.dumps(dict(policy=sha256(raw).hexdigest(),rows=rows,effects=counts,
                          cpu_ns=process_time_ns()-start)))


def probe(root,key):
    cmd = ["/usr/bin/python3","-I","-B","-"]
    if os.name=="nt":
        cmd = ["wsl.exe","-d","Ubuntu","--exec",*cmd]
    proc = subprocess.run(cmd,input=Path(__file__).read_bytes(),cwd=root,capture_output=True,timeout=90)
    if proc.returncode or proc.stderr:
        raise ValueError("Linux admission probe failed")
    return json.loads(proc.stdout)


def expected():
    return {case:dict(authorized=True,fields=fields,grant=fields,files=6,recovered=True,
                      denials={**DENIALS,**{"omit"+str(i):"fields" for i in range(len(fields))}})
            for case,fields in FIELDS.items()}


def verify(data):
    from .acceptance.oracle import require
    require(data["policy"]==POLICY and json.dumps(data["rows"],sort_keys=True)==json.dumps(expected(),sort_keys=True),
            "S21 grants")
    require(type(data["cpu_ns"]) is int and data["cpu_ns"]>=0 and
            set(data["effects"])=={"writes","external_calls","databases"} and
            all(type(v) is int and v==0 for v in data["effects"].values()),"S21 effects")


if __name__=="__main__":
    worker()
