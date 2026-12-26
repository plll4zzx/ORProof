"""Generate a diagonal minimization control with a known integral optimum."""
import argparse
import json
from pathlib import Path

from orproof.packing import digest


def fixture(n):
    if n<=0:
        raise ValueError("positive dimension expected")
    text = ("NAME test\nROWS\n N c\n"+"".join(f" G r{i}\n" for i in range(n))
            +"COLUMNS\n m 'MARKER' 'INTORG'\n"
            +"".join(f" x{i} c 1 r{i} 1\n" for i in range(n))
            +" m 'MARKER' 'INTEND'\nRHS\n"+"".join(f" v r{i} 1\n" for i in range(n))
            +"BOUNDS\n"+"".join(f" UP b x{i} 2\n" for i in range(n))+"ENDATA\n")
    raw = text.encode()
    sol = (f"=obj= {n}\n"+"".join(f"x{i} 1\n" for i in range(n))).encode()
    cert = dict(model_sha256=digest(raw),scale=1,weights={f"r{i}":1 for i in range(n)},triangles=[])
    return raw,sol,json.dumps(cert).encode()


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dimension",type=int)
    p.add_argument("--out",type=Path,required=True)
    args = p.parse_args()
    files = fixture(args.dimension)
    args.out.mkdir(parents=True,exist_ok=False)
    for name,data in zip(("model.mps","point.sol","dual.json"),files):
        (args.out/name).write_bytes(data)
