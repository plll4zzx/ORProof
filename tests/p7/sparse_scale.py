"""Generate diagonal and cycle covering controls with a known integral optimum."""
import argparse
import json
from pathlib import Path

from orproof.packing import digest


def fixture(n,cycle=False):
    if n<=0:
        raise ValueError("positive dimension expected")
    if cycle and n<3:
        raise ValueError("cycle needs at least three vertices")
    extra = lambda i: f" x{i} r{(i-1)%n} 1\n" if cycle else ""
    text = ("NAME test\nROWS\n N c\n"+"".join(f" G r{i}\n" for i in range(n))
            +"COLUMNS\n m 'MARKER' 'INTORG'\n"
            +"".join(f" x{i} c 1 r{i} 1\n"+extra(i) for i in range(n))
            +" m 'MARKER' 'INTEND'\nRHS\n"+"".join(f" v r{i} 1\n" for i in range(n))
            +"BOUNDS\n"+"".join(f" UP b x{i} 2\n" for i in range(n))+"ENDATA\n")
    raw = text.encode()
    chosen = range(0,n,2 if cycle else 1)
    sol = (f"=obj= {len(chosen)}\n"+"".join(f"x{i} 1\n" for i in chosen)).encode()
    cert = dict(model_sha256=digest(raw),scale=2 if cycle else 1,weights={f"r{i}":1 for i in range(n)},triangles=[])
    return raw,sol,json.dumps(cert).encode()


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dimension",type=int)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--cycle",action="store_true")
    args = p.parse_args()
    files = fixture(args.dimension,args.cycle)
    args.out.mkdir(parents=True,exist_ok=False)
    for name,data in zip(("model.mps","point.sol","dual.json"),files):
        (args.out/name).write_bytes(data)
