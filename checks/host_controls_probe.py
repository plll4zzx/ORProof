"""Exercise the frozen authorization and staging code in a disposable candidate copy."""
from copy import deepcopy
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, process_time_ns

sys.path.insert(0,str(Path.cwd()))
from checks import freeze
from core import admission as a
from frontends import guarded as g


def inventory(root):
    return {p.relative_to(root).as_posix():sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob("*")) if p.is_file()}


def denied(fn,*args):
    try:
        fn(*args)
    except a.Denied as exc:
        return exc.args[0]
    raise ValueError("unexpected approval")


def observe(pin):
    policy = json.loads(Path("examples/guarded/policy.json").read_bytes())
    stamp = datetime.now(timezone.utc)
    request = dict(schema="orproof.guarded-request.v1",operation="run",expect=None,
                   case="schedule",purpose="verify_instance")
    effects = dict(writes=0,launches=0,outbound=0)
    def monitor(event,args):
        if event in ("socket.connect","socket.sendto"):
            effects["outbound"] += 1
        if event in ("subprocess.Popen","os.exec","os.spawn","os.system"):
            effects["launches"] += 1
        if event=="open" and args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):
            effects["writes"] += 1

    def authorize(p,actor,req):
        return a.authorize(p,actor,req,stamp)

    # The caller supplies only the request. Project, actor and data root are host-owned.
    start = process_time_ns()
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        sys.addaudithook(monitor)
        actor = policy["actor"]
        grant = authorize(policy,actor,request)
        second = dict(policy,actor="audit",project="second",cases={"pack":policy["cases"]["pack"]})
        other = dict(request,case="pack")
        pack = authorize(second,"audit",other)
        private = deepcopy(policy)
        private["cases"]["schedule"]["source"] = "private"
        refused = {k:denied(authorize,policy,actor,dict(request,**{k:"other"})) for k in
                   ("actor","project","cache","delegate","tool","budget","destination","fields","backup")}
        refused.update(foreign=denied(authorize,second,actor,other),
                       task=denied(authorize,second,"audit",request),
                       private=denied(authorize,private,actor,request),
                       export=denied(authorize,policy,actor,dict(request,operation="export")),
                       remote=denied(authorize,policy,actor,dict(request,purpose="remote_solver")),
                       expiry=denied(a.authorize,policy,actor,request,a.timestamp(grant["until"])),
                       revoked=denied(authorize,dict(policy,cases={}),actor,request))
        no_effects = effects.copy()
        # This transport only permits a real version query. Never emulate a Linux sandbox.
        host = g.LeanHost(".",g.ROOT/"formal",base/"objects",monotonic()+30)
        def version(args):
            if args!=["--version"]:
                raise ValueError("unexpected launch")
            proc = subprocess.run(["lean",*args],capture_output=True,text=True,timeout=20)
            return proc.returncode,proc.stdout
        host.invoke = version
        _,result = host.handle(["env","lean","--version"],None)
        failures = [denied(host.handle,op,source) for op,source in (
            (["env","sh"],None),(["build","Other"],None),(["env","lean","--version","extra"],None),
            (["env","lean","--version"],"extra"),(["check","claim"],None),(["delegate","build"],None))]
        after_tools = effects.copy()
        # Only the approved inputs and locked runtime may appear in either private stage.
        first = a.snapshot(g.ROOT,grant)
        snapshots = {}
        for name,inputs in (("schedule",first),("pack",a.snapshot(g.ROOT,pack))):
            target = base/name
            g.stage(target,pin,inputs)
            snapshots[name] = inventory(target)
        unmodified = inventory(base/"schedule")==snapshots["schedule"]
        before_fault = effects.copy()
        wrong = denied(g.stage,base/"wrong","0"*64,first)
        untouched = not (base/"wrong").exists()
        if g.ROOT==Path(__file__).resolve().parents[1] or not g.ROOT.name.startswith("m1-check-"):
            raise ValueError("disposable archive required")
        # Only mutate the expendable archive, after all positive checks.
        extra = g.ROOT/"library/p7/unlisted.py"
        extra.parent.mkdir(exist_ok=True)
        with extra.open("xb") as out:
            out.write(b"# unapproved fixture\n")
        prohibited = freeze.verify(expect=pin)["prohibited"]
        g.stage(base/"extra",pin,first)
        excluded = inventory(base/"extra")==snapshots["schedule"]
        with (g.ROOT/"formal/kernel.py").open("ab") as out:
            out.write(b"\n# changed dependency\n")
        rejected = denied(g.stage,base/"replaced",pin,first)
        changed = freeze.verify(expect=pin)["changed"]
        staged = inventory(base/"replaced")
        partial = any(k=="pkg/formal/kernel.py" or k.startswith(("data/","ticket/")) for k in staged)
    return dict(stamp=stamp.isoformat(),cpu_ns=process_time_ns()-start,denied=refused,initial=no_effects,
                lean=result.strip(),failures=failures,tools=after_tools,stages=snapshots,unchanged=unmodified,
                before_fault=before_fault,wrong=wrong,untouched=untouched,prohibited=sorted(prohibited),
                excluded=excluded,changed=sorted(changed),replacement=rejected,partial=partial,
                partial_count=len(staged),cleanup=not base.exists(),effects=effects)


if __name__=="__main__":
    print(json.dumps(observe(sys.argv[1])))
