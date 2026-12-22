"""Replay M1 task interfaces against the retention candidate. No merged verdict."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import retention_candidate as rc
from .acceptance import decision, interfaces, oracle, privacy, probes, rebinding, replay
from .acceptance.oracle import require
from .layer_review import same, write

INTERFACES = "b7a1a95dec39a829c8d832c4edbed759e26b654318bdc9ee91fb35d25919b32f"


def observe(root,bundle):
    result = interfaces.check(root,bundle)
    result["rejections"] = probes.run(root,bundle)
    result["legacy"] = interfaces.compatibility(root)
    return result


def stable(data):
    result = deepcopy(data)
    for row in result["rejections"].values():
        time = row.pop("cpu_ns")
        require(type(time) is int and time>=0,"rejection cost")
    return result


def correspondence(old,current,original,archive):
    # Both replay probes consume the actual task report, which includes the host identity.
    same(decision.digest(json.dumps(old,sort_keys=True,allow_nan=False).encode()),
         decision.INTERFACE_RESULT,"reference interface checks")
    for observations,bundle in ((old,original),(current,archive)):
        task = bundle["schedule"]
        for key,value in (("wrong_contract",task),("replaced",dict(task,proof=None))):
            expected = decision.digest(json.dumps(value,sort_keys=True).encode())
            same(observations["rejections"][key]["input_sha256"],expected,key+" probe input")
    def outcomes(data):
        copy = deepcopy(data)
        for key in ("replaced","wrong_contract"):
            del copy["rejections"][key]["input_sha256"]
        return copy
    same(outcomes(old),outcomes(current),"interface results")


def diagnostics(first,second):
    for row in (first,second):
        same(privacy.failures(row),[],"task redaction")
        require(len(bytes.fromhex(row["marker_sha256"]))==32,"privacy marker")
    require(first["marker_sha256"]!=second["marker_sha256"],"reused privacy marker")
    same(first["cases"],second["cases"],"task diagnostics")


def review(root,repeated):
    record = decision._read(rc.BASE/"interfaces.json",INTERFACES)
    same([record["commit"],record["tasks"]],[rc.COMMIT,rc.TASKS],"candidate")
    archive = oracle.pinned_bundle(rc.BASE/"tasks.zip",rc.BUNDLE)
    tasks = rc.verify_tasks(root,archive)
    runs,pin = replay.transcript(repeated,rc.COMMIT)
    same(pin,rc.TASKS,"repeat run")
    same(archive,runs,"complete run and cold replay")
    original = oracle.read_bundle()
    reference = oracle.verify_tasks(root,original)
    for name in replay.TASKS:
        same(archive[name+"-index"],original[name+"-index"],"initial index "+name)
        rebinding.rest(reference[name],tasks[name],{"digest"},"task conclusion "+name)
    fresh = stable(observe(root,runs))
    same(stable(record["observations"]),fresh,"recorded interfaces")
    correspondence(stable(observe(root,original)),fresh,original,runs)
    cli = privacy.run(root)
    diagnostics(record["privacy"],cli)
    return dict(commit=rc.COMMIT,acceptance="open",tasks=rc.TASKS,evidence=INTERFACES,records=len(runs),
                observations={k:len(v) for k,v in fresh.items()},privacy=len(cli["cases"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--review",type=Path,required=True)
    parser.add_argument("--repeated",type=Path,help="fresh run from checks.retention_candidate --collect-tasks")
    args = parser.parse_args()
    with rc.checkout() as (root,_), TemporaryDirectory() as tmp:
        path = args.repeated
        if path is None:
            path = Path(tmp)/"repeated"
            replay.collect(root,path)
        result = review(root,path)
    print(json.dumps(dict(result,sha256=write(args.review,result))))


if __name__=="__main__":
    main()
