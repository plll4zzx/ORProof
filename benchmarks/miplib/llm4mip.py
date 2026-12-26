"""Local material inventory for Table 4. Never extract, execute or certify a bundle."""
import argparse
from collections import Counter
import gzip
from io import BytesIO
import json
from pathlib import Path
import tarfile

from core.math import identity, load
from core.mps import fingerprint
from .index import DATA
from .sparse_rows import demand, read

REGISTRATION = "ad56f5804752cb67fc006bbe56524595556c15b864354547cc88f6437665cf3b"


def registered():
    spec = load(DATA/"llm4mip.json")
    demand(identity("llm4mip.registration",spec)==REGISTRATION,"registration drift")
    return spec["cases"]


def payload(path, size, digest):
    with path.open("rb") as f:
        data = f.read(size+1)
    demand(len(data)==size and fingerprint(data)==digest,"archive size or digest mismatch")
    return data


def materials(directory, row):
    entry = row["archive"]
    data = payload(directory/(row["name"]+"-findings.tar.gz"),entry["bytes"],entry["sha256"])
    with tarfile.open(fileobj=BytesIO(data),mode="r:gz") as bundle:
        members = bundle.getmembers()
        demand(len(members)==entry["files"] and all(m.isfile() for m in members),"archive members")
        files = sorted(m.name for m in members)
    return dict(status="matched",sha256=entry["sha256"],files=files,
                lean_sources=sum(f.endswith(".lean") for f in files))


def source(directory, row):
    if "local_model" not in row:
        return dict(status="unregistered")
    info = row["local_model"]
    path = directory/(row["name"]+".mps.gz")
    with path.open("rb") as f:
        data = f.read(5_000_001)
    demand(len(data)<=5_000_000 and fingerprint(data)==info["gzip_sha256"],"model archive digest")
    raw = gzip.decompress(data)
    demand(len(raw)==info["bytes"] and fingerprint(raw)==info["mps_sha256"],"model digest")
    demand(raw.splitlines()[0].split()==[b"NAME",row["name"].encode()],"model name")
    cols,bounds,rows = read(raw,continuous_lower=True)
    binary = sum(marked and bounds.get(k)==("UP","1") for k,(_,marked) in cols.items())
    integral = sum(marked or bounds.get(k)==("LI","0") for k,(_,marked) in cols.items())
    nz = sum(j!=0 and v!=0 for kind,terms in rows.values() if kind!="N" for j,v in terms.items())
    counts = dict(rows=len(rows)-1,columns=len(cols),nonzeros=nz,binary=binary,integer=integral-binary,
                  continuous=len(cols)-integral,indicators=0)
    demand(counts==row["dimensions"],"source dimensions")
    lower = Counter(value for kind,value in bounds.values() if kind=="LO")
    return dict(status="profiled",sha256=info["mps_sha256"],dimensions=counts,
                continuous_lower=dict(lower),translation="unverified")


def inspect(directory):
    results = []
    for case in registered():
        row = dict(name=case["name"],proof="open")
        for key,fn in [("archive",materials),("model",source)]:
            try:
                row[key] = fn(directory,case)
            except FileNotFoundError:
                row[key] = dict(status="missing")
            except (OSError,ValueError,tarfile.TarError) as exc:
                row[key] = dict(status="rejected",reason=str(exc))
        results.append(row)
    totals = {key:dict(Counter(r[key]["status"] for r in results)) for key in ("archive","model")}
    return dict(schema="orproof.llm4mip.materials.v1",registration=REGISTRATION,registered=len(results),
                cases=results,totals=totals,acceptance="open",independent_replays=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--save",type=Path)
    mode.add_argument("--expect",type=Path)
    args = parser.parse_args()
    result = inspect(args.directory)
    if args.save:
        with args.save.open("x",encoding="utf8",newline="\n") as stream:
            json.dump(result,stream,indent=2)
            stream.write("\n")
    elif identity("materials",load(args.expect))!=identity("materials",result):
        raise SystemExit("different material inventory")
    print(json.dumps(dict(totals=result["totals"],acceptance="open",digest=identity("materials",result))))
    return int(any(r["archive"]["status"]!="matched" or r["model"]["status"] not in
                   ("profiled","unregistered") for r in result["cases"]))


if __name__=="__main__":
    raise SystemExit(main())
