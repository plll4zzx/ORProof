"""Check proof archive reproducibility in two isolated Python processes and Git trees."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns

HERE = Path(__file__).resolve()
COUNT = {"S34":5}
SCOPE = {"S34":"冻结覆盖实例的重算、归档替换与 p0033 的九个库依赖"}
INPUT = "310daebab9982841ae05ad18b74c9fb2cb1a2a082c1775e208ad824c212fc75c"


def worker():
    sys.path.insert(0,str(HERE.parent/"acceptance"))
    from agent_checks import Effects
    sys.path.insert(0,str(Path.cwd()))
    from core.math import Diagnostic
    from core.synthesis.research import replay
    from formal.gap import prove
    pin = json.load(sys.stdin)
    raw = Path("examples/gap/cover.json").read_bytes().replace(b"\r\n",b"\n")
    if sha256(raw).hexdigest()!=INPUT:
        raise ValueError("input differs")
    monitor = Effects(Path.cwd()/"unused")
    sys.addaudithook(monitor)
    runs = {tag:prove(json.loads(raw),**opts,**({} if pin is None else {"replay":pin[tag]}))
            for tag,opts in (("fixed",dict(actions=[])),("search",{}))}
    report = runs["search"]
    rejected = {}
    if pin is not None:
        for label,edit in (
                ("work",lambda r:r["work"].update(executions=0)),
                ("toolchain",lambda r:r["proof"].update(toolchain="unregistered")),
                ("module",lambda r:r["proof"].update(module="0"*64)),
                ("source",lambda r:r["proof"]["sources"].popitem())):
            fake = deepcopy(pin["search"])
            edit(fake)
            try:
                replay(fake,report)
                rejected[label] = "accepted"
            except Diagnostic as e:
                rejected[label] = e.code
    print(json.dumps(dict(runs=runs,rejected=rejected,effects=monitor.counts),allow_nan=False))


def run(root,saved=None):
    proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE)],cwd=root,capture_output=True,
                          input=json.dumps(saved).encode(),timeout=900)
    if proc.returncode or proc.stderr:
        raise ValueError("archive worker failed")
    return json.loads(proc.stdout)


def probe(root,key):
    from .acceptance import candidate,migration
    start = monotonic_ns()
    first = run(root)
    with candidate.checkout(migration.CLIENT_FIX) as second:
        cold = run(second,first["runs"])
        record = cold["runs"]["search"]
        files = record["proof"]["sources"]
        tree = json.loads((second/"examples/miplib/p0033-tree.json").read_bytes())
        def digest(path):
            return sha256(path.read_text(encoding="utf8").encode()).hexdigest()
        dependencies = {k:digest(second/"formal"/k)==v for k,v in files.items()}
        mip = {k:digest(second/"formal/ORProof"/(k+".lean"))==v for k,v in tree["libraries"].items()}
    result = dict(positive=dict(status=record["status"],same=cold["runs"]==first["runs"],
                                fixed=cold["runs"]["fixed"]["status"],upper=record["graph"]["result"]["upper"],
                                lower=record["graph"]["result"]["lower"],baseline=record["baseline"]["upper"],
                                point=record["graph"]["result"]["point"],
                                toolchain=record["proof"]["toolchain"].split(",")[0].split()[-1]),
                  negative=cold["rejected"],independent=dict(sources=len(files),verified=all(dependencies.values()),
                                                             libraries=len(mip),stable=all(mip.values())))
    return dict(result=result,elapsed_ns=monotonic_ns()-start,input_sha256=INPUT,report_id=record["id"],
                module=record["proof"]["module"],execution=["prove(cover, actions=[])","prove(cover)","replay"],
                fixed_id=cold["runs"]["fixed"]["id"],fixed_module=cold["runs"]["fixed"]["proof"]["module"],
                effects={k:first["effects"][k]+cold["effects"][k] for k in first["effects"]})


def expected(key):
    return dict(positive=dict(status="proved",same=True,fixed="open",baseline=12,upper=5,lower=5,
                              point=[0,1,0],toolchain="4.19.0"),
                negative=dict.fromkeys(("work","toolchain","module","source"),"E_REPLAY"),
                independent=dict(sources=15,verified=True,libraries=9,stable=True))


def verify(data):
    from .acceptance.oracle import require
    require(data["input_sha256"]==INPUT and data["version"]["toolchain"]=="leanprover/lean4:v4.19.0"
            and data["execution"]==["prove(cover, actions=[])","prove(cover)","replay"]
            and data["fixed_id"]=="7666062411df5e4940999c59192ad047411c8922b997ca82b0a2ba2f53cc1a1b"
            and data["fixed_module"]=="c4ca6d75d6866ac7827c6d57f769f82849feb06e62074b95f8d1821bcb5d8837"
            and data["report_id"]=="2763442454e2335f87e292eb5001caa3a165d043acbf058d8d21c95bec5a2279"
            and data["module"]=="730f71afa6d814bb5fe3c622d935df6812794304aed2abda522a41216a9698eb",
            "S34 different archive")
    require(json.dumps(data["result"],sort_keys=True)==json.dumps(expected("S34"),sort_keys=True),
            "S34 reconstruction")
    require(type(data["elapsed_ns"]) is int and data["elapsed_ns"]>0 and
            all(type(v) is int for v in data["effects"].values()) and data["effects"]==
            dict(external_calls=16,file_write_requests=20,other_databases=0,journal_connections=0),
            "S34 effects")


if __name__=="__main__":
    worker()
