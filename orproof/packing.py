"""Check integer minimization bounds against MPS bytes and a feasible SOL."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CHECKER = Path(__file__).resolve().parents[1]/"library/p7/SparsePoint.lean"


def digest(data):
    return sha256(data).hexdigest()


def unique(pairs):
    result = {}
    for name,value in pairs:
        if name in result:
            raise ValueError("duplicate key "+name)
        result[name] = value
    return result


def label(row):
    if not isinstance(row,str) or not row.isascii() or not row.isprintable() or not row or " " in row:
        raise ValueError("invalid row name")
    return row


def integer(value):
    if type(value) is not int:
        raise ValueError("expected integer")
    return value


def encode(raw, model):
    doc = json.loads(raw,object_pairs_hook=unique)
    if type(doc) is not dict or set(doc)!={"model_sha256","scale","weights","triangles"}:
        raise ValueError("invalid certificate fields")
    if doc["model_sha256"]!=digest(model):
        raise ValueError("certificate belongs to another model")
    if not isinstance(doc["weights"],dict) or not isinstance(doc["triangles"],list):
        raise ValueError("invalid certificate shape")
    lines = [f"=obj= {integer(doc['scale'])}"]
    for row,value in doc["weights"].items():
        lines.append(f"{label(row)} {integer(value)}")
    for cut in doc["triangles"]:
        if type(cut) is not list or len(cut)!=2 or type(cut[0]) is not list or len(cut[0])!=3:
            raise ValueError("expected three source rows and a weight")
        lines.append(f"=triangle= {integer(cut[1])} "+" ".join(map(label,cut[0])))
    return ("\n".join(lines)+"\n").encode("ascii")


def check(model,point,certificate):
    dual = encode(certificate,model)
    with TemporaryDirectory() as name:
        work = Path(name)
        for file,data in [("model.mps",model),("point.sol",point),("dual.txt",dual)]:
            (work/file).write_bytes(data)
        r = subprocess.run(["lean","--run",str(CHECKER),"model.mps","point.sol","dual","dual.txt"],
                           cwd=work,capture_output=True,encoding="utf8",timeout=900)
    if r.returncode:
        raise ValueError(r.stderr[-500:] or r.stdout[-500:])
    line, = r.stdout.splitlines()
    if not line.startswith("point_checked "):
        raise ValueError("missing point replay")
    info = unique([t.split("=",1) for t in line.split()[1:]])
    lower,upper = int(info["integer_lower"]),int(info["objective"])
    scale,bound = int(info["scale"]),int(info["bound"])
    if lower>upper or scale<=0 or lower!=-(-bound//scale):
        raise ValueError("inconsistent bounds")
    return dict(scope="runtime_integer_bounds",original_model_kernel_proof="open",
                model_sha256=digest(model),candidate_sha256=digest(point),
                certificate_sha256=digest(certificate),checker_sha256=digest(CHECKER.read_bytes()),
                observation=line,lower=lower,upper=upper,gap=upper-lower,
                triangles=int(info.get("triangles",0)))


def read(path):
    raw = path.read_bytes()
    return gzip.decompress(raw) if path.suffix==".gz" else raw


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model",type=Path)
    parser.add_argument("point",type=Path)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--save",type=Path)
    args = parser.parse_args(argv)
    try:
        result = check(read(args.model),read(args.point),args.certificate.read_bytes())
        text = json.dumps(result,indent=2)
        if args.save:
            with args.save.open("x",encoding="utf8") as f:
                f.write(text+"\n")
        print(text)
    except (ValueError,OSError,subprocess.TimeoutExpired) as exc:
        parser.error(str(exc))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
