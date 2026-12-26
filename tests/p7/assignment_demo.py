"""Replay public MIPLIB inputs. Python coordinates files, never decides optimality."""
import argparse
from decimal import Decimal
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

from checks.freeze import ROOT
from orproof.driver import study

BASE = ROOT/"examples/p7/miplib"
INDEX = BASE/"assignment.json"
SOURCE = BASE/"FourResources.orp"
LEAN = ROOT/"library/p7/SparsePoint.lean"
PIN = "2fda9fecf5721eec513e8afe5222948f87578ef3524beb26ba6b9b267259c2a7"


def digest(data):
    return sha256(data).hexdigest()


def manifest():
    raw = INDEX.read_bytes()
    if digest(raw) != PIN:
        raise ValueError("changed experiment manifest")
    data = json.loads(raw)
    if digest(SOURCE.read_bytes()) != data["program_sha256"]:
        raise ValueError("changed proof source")
    return data


def read_input(folder, name, ext, pins, download):
    key = name+"."+ext+".gz"
    path = folder/key
    prefix = "WebData/instances/" if ext=="mps" else "downloads/solutions/"+name+"/1/"
    if not path.exists() and download:
        with urlopen("https://miplib.zib.de/"+prefix+key,timeout=90) as response:
            data = response.read(5_000_001)
        if digest(data) != pins[0]:
            raise ValueError("unexpected download "+key)
        with path.open("xb") as f:
            f.write(data)
    data = path.read_bytes()
    if digest(data) != pins[0]:
        raise ValueError("archive drift "+key)
    raw = gzip.decompress(data)
    if digest(raw) != pins[1]:
        raise ValueError("source drift "+key)
    return raw


def rounded_hint(raw):
    # Only proposes a new point. SparsePoint checks exact integrality, every
    # bound, row and the objective again without any tolerance.
    lines = []
    for row in raw.decode("ascii").splitlines():
        if row.strip():
            name,value = row.split()
            lines.append(f"{name} {round(Decimal(value))}\n")
    return "".join(lines).encode("ascii")


def proof(out):
    data = manifest()
    text = SOURCE.read_text(encoding="utf8")
    result = study(None,text,out/"proof",entry=SOURCE,action="lemmas")
    if result.get("status")!="lemmas_checked" or result.get("audit")!="accepted":
        raise ValueError("ORProof proof failed: "+str(result.get("issue")))
    statement, = [line for line in text.splitlines() if line.startswith("theorem projected(")]
    groups = ["c0 c1 c2 c3"]
    for u,v in data["edges"]:
        groups.append(" ".join(f"x{u}_{v}_{i}" for i in range(4)))
    (out/"groups.txt").write_bytes(("\n".join(groups)+"\n").encode("ascii"))
    return statement, "\n".join(groups)+"\n", result["module"]


def nurse_dual():
    raw = (BASE/"nurse.json").read_bytes()
    if digest(raw) != "307fa5470b3fe99b3e457997c657e46b8a02caa658ce9eb685196b7195a0d87d":
        raise ValueError("changed nurse certificate")
    data = json.loads(raw)
    return f"=obj= {data['scale']}\n" + "".join(
        f"{r} {w}\n" for r,w in data["weights"].items())


def replay(model, point, work, witness=None, dual=None):
    (work/"model.mps").write_bytes(model)
    (work/"point.sol").write_bytes(point)
    cmd = ["lean","--run",str(LEAN),"model.mps","point.sol"]
    if witness is not None:
        (work/"groups.txt").write_bytes(witness.encode("ascii"))
        cmd.extend(["four","groups.txt"])
    if dual is not None:
        (work/"dual.txt").write_bytes(dual.encode("ascii"))
        cmd.extend(["dual","dual.txt"])
    return subprocess.run(cmd,cwd=work,capture_output=True,encoding="utf8",timeout=900)


def run(name, folder, out, download, checked):
    pins = manifest()["cases"][name]
    model,point = (read_input(folder,name,k,pins[k],download) for k in ("mps","sol"))
    projected = name.startswith("chromaticindex")
    hint = name=="nursesched-medium-hint03"
    record = {"instance":name,"source":pins,"original_model_kernel_proof":"open"}
    if hint:
        record["published_objective"] = point.split()[1].decode()
        point = rounded_hint(point)
        (out/(name+".candidate.sol")).write_bytes(point)
    record["candidate_sha256"] = digest(point)
    dual = nurse_dual() if hint else None
    with TemporaryDirectory() as temp:
        r = replay(model,point,Path(temp),checked[1] if projected else None,dual)
    if r.returncode:
        raise ValueError(name+": "+r.stderr[-500:])
    lines = r.stdout.splitlines()
    if not lines or not lines[0].startswith("point_checked "):
        raise ValueError("missing point replay")
    record["observation"] = lines[0]
    if projected:
        if lines[1:] != [checked[0]]:
            raise ValueError("different projected obligation")
        if " objective=4 optimality=open" not in lines[0]:
            raise ValueError("point does not meet the proved lower bound")
        record.update(statement=lines[1],projection="runtime_match",lower_bound_module=checked[2],
                      scope="matching_bounds_under_runtime_translation")
    elif hint:
        if not lines[0].endswith(" objective=115 optimality=open scale=13200 weighted=290 bound=441784 integer_lower=34"):
            raise ValueError("unexpected nurse bounds")
        record.update(scope="runtime_integer_bounds",lower=34,upper=115,
                      dual_sha256=digest(dual.encode("ascii")))
    else:
        record["scope"] = "point_only"
    return record


def main():
    reg = manifest()
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("case",choices=["proof","all",*reg["cases"]])
    args.add_argument("--data",type=Path,default=ROOT/".tools"/"public-assignment")
    args.add_argument("--download",action="store_true")
    args.add_argument("--out",type=Path,required=True)
    a = args.parse_args()
    out = a.out.resolve()
    try:
        out.relative_to((ROOT/".tools").resolve())
    except ValueError:
        if out.is_relative_to(ROOT):
            args.error("put evidence under .tools or outside the checkout")
    if a.download and a.data.resolve().is_relative_to(ROOT) and not a.data.resolve().is_relative_to((ROOT/".tools").resolve()):
        args.error("download under .tools or outside the checkout")
    out.mkdir(parents=True,exist_ok=False)
    selected = list(reg["cases"]) if a.case=="all" else ([] if a.case=="proof" else [a.case])
    if selected and a.download:
        a.data.mkdir(parents=True,exist_ok=True)
    checked = None
    if not selected or any(n.startswith("chromaticindex") for n in selected):
        checked = proof(out)
        print("Projected lower bound 4 and relaxed counterexample checked",checked[2],flush=True)
    for name in selected:
        record = run(name,a.data,out,a.download,checked)
        (out/(name+".json")).write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
        print(name,record["observation"],record["scope"],flush=True)


if __name__=="__main__":
    main()
