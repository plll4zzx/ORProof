"""Execute registered R/Q and package tests from a fresh frozen source tree."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve()
MODELING = tuple(f"P1-{n:02}" for n in range(1,11)) + ("R01","R02","R03","R04","R20","R21","R25")


def checker():
    return sha256(HERE.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def groups(registry, keys):
    if not keys or len(keys)!=len(set(keys)) or set(keys)-registry.keys():
        raise ValueError("invalid criteria")
    result = {key:registry[key]["tests"] for key in keys}
    if any(not names or len(names)!=len(set(names)) for names in result.values()):
        raise ValueError("empty or duplicated test list")
    return result


def names(by_item):
    return sorted({name for tests in by_item.values() for name in tests})


def worker(pin, keys):
    sys.path.insert(0,str(Path.cwd()))
    from checks import m1
    version,_,_ = m1.prepare(pin)
    registry = {**m1.trace.audit(require_current=True)["items"],**m1.packages.check([],True)["evidence"]}
    by_item = groups(registry,keys)
    selected = names(by_item)
    if m1.select(selected,"portable")!=selected:
        raise ValueError("native runner required")
    result = m1.collect(version,selected,"portable")
    print(json.dumps(dict(groups=by_item,result=result)))


def verify(data, binding, registry, keys):
    from .acceptance import migration
    from .acceptance.oracle import require
    expected = groups(registry,keys)
    require(data["schema"]=="orproof.criteria-tests.v1" and data["checker"]==checker()
            and data["acceptance"]=="open" and data["groups"]==expected and
            data["commit"]==binding["commit"]==migration.CLIENT_FIX and
            binding["version"]["baseline"]==migration.PINS[migration.CLIENT_FIX],"test scope")
    result = data["result"]
    tests = names(expected)
    require(result["schema"]=="orproof.m1-run.v1" and result["suite"]=="portable" and
            result["acceptance"]=="open" and result["version"]==binding["version"] and
            result["status"]=="observed" and result["incidents"]==[] and
            type(result["ran"]) is int and result["ran"]==len(tests) and
            result["tests"]==dict.fromkeys(tests,"passed"),"unobserved or failed registered test")


def main():
    from .acceptance import candidate,migration
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--items",nargs="+",default=MODELING)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    commit = migration.CLIENT_FIX
    with candidate.checkout(commit) as root:
        proc = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE),
                               migration.PINS[commit],*args.items],cwd=root,capture_output=True,timeout=5400)
    if proc.returncode or proc.stderr:
        raise RuntimeError("criteria runner failed: "+proc.stderr.decode("utf8","replace")[-600:])
    data = dict(schema="orproof.criteria-tests.v1",checker=checker(),commit=commit,
                acceptance="open",**json.loads(proc.stdout))
    raw = (json.dumps(data,sort_keys=True,indent=2)+"\n").encode()
    with args.output.open("xb") as out:
        out.write(raw)
    r = data["result"]
    print(json.dumps(dict(status=r["status"],sha256=sha256(raw).hexdigest(),ran=r["ran"],
                          incomplete=[k for k,v in r["tests"].items() if v!="passed"])))
    return int(r["status"]!="observed")


if __name__=="__main__":
    if __package__:
        sys.exit(main())
    worker(sys.argv[1],sys.argv[2:])
