"""Replay the S25 idle inspection and off-guest synthetic restore drill."""
import argparse
import base64
import json
import os
from pathlib import Path
import platform
import subprocess
from tempfile import TemporaryDirectory
from threading import Timer

from . import retention_candidate as rc
from .acceptance import decision
from .acceptance.oracle import require
from .layer_review import same, write

BACKUP = "d9d81d9b66be5a25665dd7f60a9e402f9acc1465ca358a00771a40483c225081"
PROBE = Path(__file__).with_name("retention_drill.py")


def expected(root):
    grant = json.loads((root/"examples/guarded/policy.json").read_bytes())["cases"]["schedule"]
    same(grant["source"],"synthetic","fixture only")
    files = {}
    for key in ("task","changes"):
        files["ticket/"+key+".json"] = (root/grant[key]["path"]).read_bytes()
    imports = json.loads(files["ticket/task.json"])["imports"]
    for ref in imports.values():
        files["data/"+ref["path"]] = (root/ref["path"]).read_bytes()
    files["objects/partial"] = b"synthetic"
    require(len(files)==9,"backup scope")
    return json.dumps({k:base64.b64encode(v).decode() for k,v in files.items()},sort_keys=True).encode()


def capture(command):
    with rc.checkout() as (root,_):
        source = expected(root)
    pin = decision.digest(source)
    with TemporaryDirectory() as tmp, subprocess.Popen(command,stdin=subprocess.PIPE,stdout=subprocess.PIPE) as guest:
        timer = Timer(60,guest.kill)
        timer.start()
        try:
            backup = Path(tmp)/"fixture"
            raw = guest.stdout.readline(len(source)+2)
            require(raw==source+b"\n","unexpected snapshot")
            with backup.open("xb") as stream:
                stream.write(raw[:-1])
                stream.flush()
                os.fsync(stream.fileno())
            del source,raw
            guest.stdin.write(b"saved\n")
            guest.stdin.flush()
            for _ in range(2):
                require(guest.stdout.readline(10)==b"restore\n","restore request")
                content = backup.read_bytes()
                require(decision.digest(content)==pin,"changed snapshot")
                guest.stdin.write(content+b"\n")
                guest.stdin.flush()
                del content
            backup.unlink()
            data = json.loads(guest.stdout.read(16384),object_pairs_hook=decision._unique)
            require(guest.wait(timeout=5)==0 and not backup.exists(),"drill incomplete")
        finally:
            timer.cancel()
            if guest.poll() is None:
                guest.kill()
    return dict(commit=rc.COMMIT,guest=data,host=platform.system(),archive=pin,removed=not backup.exists())


def verify(root,data):
    guest = data["guest"]
    obs = guest["observed"]
    same([data["commit"],guest["version"],guest["collector"]],
         [rc.COMMIT,rc.VERSION,decision.digest(PROBE.read_bytes().replace(b"\r\n",b"\n"))],"drill sources")
    same([guest["runtime"],guest["acceptance"],guest["verifier"],data["removed"],data["host"]],
         [["Linux","aarch64","3.12.3"],"open","substituted",True,"Darwin"],"drill scope")
    pin = decision.digest(expected(root))
    same([data["archive"],obs["archive"]],[pin,pin],"nine synthetic files")
    same([obs["exit"],obs["copies"],obs["interval_ms"]],[17,2,200],"client interruption")
    before,after,status = obs["busy"]
    require(status=="busy" and before<=after<=obs["released"],"live workspace")
    ticks = obs["ticks"]
    require(obs["busy"] in ticks and obs["released"]<=obs["exited"]<=obs["withdrawn"],"lost client exit")
    for start,end,status in ticks:
        require(type(start) is int and type(end) is int and 0<start<=end and
                status in ("ready","running","busy"),"inspection tick")
    gaps = [y[0]-x[1] for x,y in zip(ticks,ticks[1:])]
    require(gaps and min(gaps)>0 and max(gaps)<10**9,"inspection gap")
    deadline = obs["deadline"]
    revoked,expired = obs["restores"]
    require(obs["first"]["end"]<=obs["withdrawn"]<=revoked["at"] and
            revoked["checked"]<deadline<expired["at"],"withdrawal or expiry order")
    same([revoked["denied"],expired["denied"]],["policy","window"],"rejected requests")
    require(any(revoked["checked"]<a<=b<deadline and s=="ready" for a,b,s in ticks),"idle checks")
    delays = []
    for count,(trigger,sweep) in enumerate([(obs["released"],obs["first"]),
                                            (revoked["at"],revoked["inspection"]),
                                            (expired["at"],expired["inspection"])]):
        same([sweep["status"],sweep["restored"]],["ready" if count else "running",count],"stop and restores")
        require([sweep[k] for k in ("start","end","status")] in ticks,"missing cleanup observation")
        require(sweep["start"]<=sweep["cleared"]<=sweep["end"] and
                trigger<=sweep["cleared"]<=trigger+5*10**9,"cleanup time")
        if count:
            action = obs["restores"][count-1]
            same([action["snapshots"],action["verifications"]],[0,0],"restored data used")
            require(sweep["end"]<=action["checked"],"request preceded inspection")
        delays.append(sweep["cleared"]-trigger)
    return dict(commit=rc.COMMIT,acceptance="open",verifier=guest["verifier"],host=data["host"],
                delays_ns=delays,ticks=len(ticks),max_gap_ns=max(gaps),deadline_ns=deadline,
                cleared_ns=obs["first"]["cleared"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--capture",type=Path)
    action.add_argument("--review",type=Path)
    parser.add_argument("command",nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if args.capture:
        require(args.command[:1]==["--"] and len(args.command)>1,"guest command")
        record = capture(args.command[1:])
        pin = write(args.capture,record)
    else:
        require(not args.command,"unexpected command")
        record = decision._read(rc.BASE/"backup.json",BACKUP)
    with rc.checkout() as (root,_):
        result = verify(root,record)
    if args.review:
        pin = write(args.review,result)
    print(json.dumps(dict(result,sha256=pin)))


if __name__=="__main__":
    main()
