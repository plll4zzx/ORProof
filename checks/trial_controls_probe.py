"""Exercise a precommitted known-input replay. Never start a solver or modify the archive."""
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from time import process_time_ns

sys.path.insert(0,str(Path.cwd()))
from core.math import Diagnostic, identity, load
from library.allocation import replication, study


def observe(schedule, digest):
    plan_file = Path("examples/portfolio/repeated.json")
    archive_file = plan_file.with_name("repeated-results.json")
    plan = load(plan_file)
    # Resolve platform metadata before measuring file effects in the replay.
    study.environment()
    stamp = datetime.now(timezone.utc).isoformat()
    effects = dict(writes=0,external_calls=0,solves=0)
    start = process_time_ns()
    def audit(event,args):
        if event in ("subprocess.Popen","os.system","os.exec","os.spawn","socket.connect","socket.sendto"):
            effects["external_calls"] += 1
        if ((event=="open" and args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC)) or
                event in ("os.remove","os.rename","os.mkdir","os.link","os.symlink","os.truncate")):
            effects["writes"] += 1
    def profile(frame,event,arg):
        if event=="call" and frame.f_code is study.run.__code__:
            effects["solves"] += 1
            raise ValueError("solver launched in replay")
    sys.addaudithook(audit)
    sys.setprofile(profile)
    def hashes():
        return [sha256(p.read_bytes().replace(b"\r\n",b"\n")).hexdigest() for p in (plan_file,archive_file)]
    before = replication.prepare(plan)[0]
    if before["id"]!=schedule:
        raise ValueError("schedule drift")
    initial = hashes()
    saved = load(archive_file)
    if saved["digest"]!=digest:
        raise ValueError("archive drift")
    result = replication.repeated(plan,saved,expected=schedule)
    errors = {}
    for case in ("threshold","seed","budget","order","control","omit_timeout","only_success","hide_worst"):
        changed,trial = deepcopy(plan),deepcopy(saved)
        if case=="threshold":
            changed["quality"]["tolerance"]["rat"][0] += 1
        elif case=="seed":
            changed["seeds"][0] += 10
        elif case=="budget":
            changed["budget"]["wall_ms"] += 1
        elif case=="order":
            changed["seeds"].reverse()
        elif case=="control":
            changed["modes"].pop()
        elif case=="omit_timeout":
            i = next(i for i,r in enumerate(trial["rows"]) if r["outcome"]=="timeout")
            trial["runs"].pop(i)
            trial["rows"].pop(i)
        elif case=="only_success":
            trial["rows"] = [r for r in trial["rows"] if r["admitted"]]
        else:
            contrast = trial["summary"]["tiers"][-1]["contrasts"]["flow -> cooperative"]
            contrast["deltas"] = [r for r in contrast["deltas"] if r["moved_delta"]<=0]
            contrast["worse"] = 0
        trial["digest"] = identity("allocation.repetitions",{k:v for k,v in trial.items() if k!="digest"})
        try:
            replication.repeated(changed,trial,expected=schedule)
        except Diagnostic as exc:
            errors[case] = [exc.code,exc.path]
        else:
            raise ValueError("alteration admitted: "+case)
    sys.setprofile(None)
    return dict(schedule=before["id"],digest=result["digest"],summary=result["summary"],errors=errors,
                stamp=stamp,initial=initial,final=hashes(),effects=effects,cpu_ns=process_time_ns()-start)


if __name__=="__main__":
    print(json.dumps(observe(*sys.argv[1:])))
