"""Collect separately registered tests for capabilities used before their milestone."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve()
TESTS = {
    "S03":"tests.test_obligations.PathChecks.test_runtime_coverage_is_not_a_family_proof",
    "S09":"tests.test_symbolic_map.TransferTests.test_relaxation_never_implies_recovery",
    "S10":"tests.test_refinement.Refinement.test_equal_cost_does_not_hide_a_different_decision",
}


def worker(baseline):
    sys.path.insert(0,str(Path.cwd()))
    from checks import m1
    version,_,_ = m1.prepare(baseline)
    row = m1.collect(version,sorted(TESTS.values()),"portable")
    print(json.dumps(row))


def checker():
    return sha256(HERE.read_bytes().replace(b"\r\n",b"\n")).hexdigest()


def verify(row,version):
    from .acceptance import migration
    from .acceptance.oracle import require
    require(row["schema"]=="orproof.additional-tests.v1" and row["commit"]==migration.CLIENT_FIX and
            row["checker"]==checker() and row["names"]==TESTS and row["acceptance"]=="open","additional scope")
    result = row["result"]
    require(version["baseline"]==migration.PINS[migration.CLIENT_FIX] and result["version"]==version and
            result["schema"]=="orproof.m1-run.v1" and result["suite"]=="portable" and not result["incidents"]
            and result["status"]=="observed" and result["ran"]==len(TESTS)
            and result["tests"]==dict.fromkeys(TESTS.values(),"passed"),"additional tests")


def main():
    from .acceptance import candidate,migration
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    commit = migration.CLIENT_FIX
    with candidate.checkout(commit) as root:
        child = subprocess.run([sys.executable,"-I","-B","-X","utf8",str(HERE),migration.PINS[commit]],
                               cwd=root,capture_output=True,timeout=1200)
        if child.returncode or child.stderr:
            raise ValueError("additional test runner failed")
        result = json.loads(child.stdout)
    row = dict(schema="orproof.additional-tests.v1",commit=commit,names=TESTS,checker=checker(),
               result=result,acceptance="open")
    raw = (json.dumps(row,sort_keys=True,indent=2)+"\n").encode()
    with args.output.open("xb") as f:
        f.write(raw)
    print(json.dumps(dict(sha256=sha256(raw).hexdigest(),status=result["status"],tests=result["tests"])))
    verify(row,result["version"])


if __name__=="__main__":
    main() if __package__ else worker(sys.argv[1])
