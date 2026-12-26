"""Bind a nested half-integral certificate to an integer MPS and a feasible point."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from . import packing


def encode(raw, model):
    doc = json.loads(raw, object_pairs_hook=packing.unique)
    if type(doc) is not dict or set(doc) != {"model", "scale", "cuts", "weights"}:
        raise ValueError("invalid rounding certificate")
    if doc["model"] != packing.digest(model):
        raise ValueError("certificate belongs to another model")
    if type(doc["cuts"]) is not list or type(doc["weights"]) is not list:
        raise ValueError("expected ordered arrays")
    scale = packing.integer(doc["scale"])
    if scale <= 0:
        raise ValueError("expected positive scale")
    lines = [str(scale)]
    for i, cut in enumerate(doc["cuts"]):
        if (type(cut) is not list or len(cut) != 2 or
                any(type(a) is not list for a in cut) or not cut[0]):
            raise ValueError(f"expected sources and upper adjustments for cut {i}")
        ids = [packing.integer(v) for part in cut for v in part]
        if min(ids) < 0:
            raise ValueError("negative row or column index")
        lines.append(f"cut {len(cut[0])} "+" ".join(map(str, ids)))
    for pair in doc["weights"]:
        if type(pair) is not list or len(pair) != 2:
            raise ValueError("expected weighted row")
        i, w = map(packing.integer, pair)
        if i < 0:
            raise ValueError("negative weight index")
        lines.append(f"weight {i} {w}")
    return ("\n".join(lines)+"\n").encode("ascii")


def check(model, point, certificate):
    proof = encode(certificate, model)
    checker = packing.CHECKER.read_bytes()
    with TemporaryDirectory() as directory:
        work = Path(directory)
        for name, data in (("model.mps", model), ("point.sol", point),
                           ("proof.txt", proof), ("Replay.lean", checker)):
            (work/name).write_bytes(data)
        r = subprocess.run(["lean", "--run", "Replay.lean", "model.mps", "point.sol",
                            "rounding", "proof.txt"], cwd=work, capture_output=True,
                           encoding="utf8", timeout=900)
    if r.returncode:
        raise ValueError(r.stderr[-500:] or r.stdout[-500:])
    line, = r.stdout.splitlines()
    if not line.startswith("point_checked "):
        raise ValueError("missing point replay")
    info = packing.unique([t.split("=", 1) for t in line.split()[1:]])
    k, b, z, u = (int(info[key]) for key in ("scale", "bound", "integer_lower", "objective"))
    if k <= 0 or z != -(-b//k) or z > u:
        raise ValueError("inconsistent exact interval")
    return dict(scope="runtime_integer_bounds", original_model_kernel_proof="open",
                model_sha256=packing.digest(model), candidate_sha256=packing.digest(point),
                certificate_sha256=packing.digest(certificate), checker_sha256=packing.digest(checker),
                proof_sha256=packing.digest(proof), observation=line, scale=k, numerator=b,
                lower=z, upper=u, gap=u-z, cuts=int(info["cuts"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("point", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    result = check(packing.read(args.model), packing.read(args.point), args.certificate.read_bytes())
    text = json.dumps(result, indent=2)
    if args.save:
        with args.save.open("x", encoding="utf8") as f:
            f.write(text+"\n")
    print(text)
