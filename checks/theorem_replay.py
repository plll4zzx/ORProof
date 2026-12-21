"""Recheck the archived M1 Lean module without loading the candidate Python generator."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from .acceptance import candidate, decision, migration
from .acceptance.oracle import require
from .layer_review import same
from .theorem_review import graph_check

# Fixed separately from the JSON, before compiling anything read from an archive.
MODULE = "c74ef41967add5d6459d272f3eadea5f8c55d25e913db723c8089153196b65c4"
ALLOWED = {"propext","Quot.sound","Classical.choice"}


def selected(data):
    require(data["schema"]=="orproof.criteria-review.v1" and data["reviewer"]=="checks.theorem_review"
            and data["binding"]["commit"]==migration.CLIENT_FIX and
            data["binding"]["version"]["baseline"]==migration.PINS[migration.CLIENT_FIX],"replay scope")
    facts = data["facts"]
    proof = facts["proof"]
    raw = (proof["source"]+proof["appendix"]).encode("utf8")
    same(decision.digest(raw),MODULE,"approved Lean module")
    graph_check(proof,facts["program_sha256"])
    return raw,proof["axioms"]


def read_audits(output,expected):
    actual = {}
    for line in output.splitlines():
        require("ORPROOF_FORBIDDEN" not in line,"forbidden dependency")
        if not line.lstrip().startswith("ORPROOF_AXIOMS"):
            continue
        match = re.fullmatch(r"ORPROOF_AXIOMS ([\w.]+) ?([\w.,]*)",line)
        require(match is not None,"invalid audit line")
        name,values = match.groups()
        deps = values.split(",") if values else []
        require(name not in actual and len(set(deps))==len(deps) and set(deps)<=ALLOWED,"invalid audit "+name)
        actual[name] = sorted(deps)
    require(len(actual)==43,"incomplete Lean audit")
    same(actual,expected,"replayed axiom inventory")
    return actual


def replay(data):
    raw,expected = selected(data)
    with candidate.checkout(migration.CLIENT_FIX) as root:
        formal = root/"formal"
        def lake(*args):
            result = subprocess.run(["lake",*args],cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                    text=True,encoding="utf8",timeout=600)
            if result.returncode:
                raise ValueError("Lean replay failed "+result.stdout[-400:])
            return result.stdout
        toolchain = lake("env","lean","--version").strip()
        require(toolchain.startswith("Lean (version 4.19.0,"),"wrong Lean version")
        lake("build","ORProof.Performance","ORProof.Allocation","ORProof.Audit")
        name = "Recheck.lean"
        with (formal/name).open("xb") as module:
            module.write(raw)
        audits = read_audits(lake("env","lean",name),expected)
    return dict(schema="orproof.lean-replay.v1",module=MODULE,toolchain=toolchain,axioms=audits,
                status="kernel_checked",scope="archived_lean_module",implementation="open",acceptance="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record",nargs=2,required=True,metavar=("ARTIFACT","SHA256"))
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    data = decision._read(Path(args.record[0]),args.record[1])
    result = dict(replay(data),record=args.record[1])
    raw = (json.dumps(result,indent=2,sort_keys=True)+"\n").encode()
    with args.output.open("xb") as out:
        out.write(raw)
    print(json.dumps(dict(status=result["status"],declarations=len(result["axioms"]),
                          sha256=decision.digest(raw),acceptance="open")))


if __name__=="__main__":
    main()
