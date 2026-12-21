"""Reconstruct one pending M1 review from its registered evidence and run the main inspector."""
import argparse
from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from . import (algorithm_review,criteria_review,joint_review,layer_review,modeling_review,
               program_review,protocol_review,synthesis_review,theorem_review)
from .acceptance import candidate,decision
from .acceptance.__main__ import evaluate
from .acceptance.oracle import require
from .layer_review import same

BASE = candidate.EVIDENCE/"bcee359"
ARCHIVE = "061fa483c449f1aae0b11295a39f15ffb36bd9459921f39362202997e004c09c"
REGRESSION = "1c1e70959c9eb5252a4d70f8fdd9f2962bd11ad31309b7dc3ac58c89caaf74ad"
HEAD = "d3f7f7a7e88c9704515dbef00fd0fe26ceb71c041694552a21b66f497a5b9fce"
RUNNER = "d19dee308a1ee801267e93f9a09ec2d1e872c43b3968e3e5cdcf5e534f2c5748"
RECEIPT = "c024c1e97e799d5076654c653e7ad0f67a172dceda610040eb8a2804b66e2452"
TASKS = "38f663c34a82be457ec8e82b5fccc594034fcf6a042e1decc1fa5577f14e9030"
SAFETY = "c9f2a266687fc92ff8f6989f24fb47ecb46abbfcdac6edd5d22a7031e707c09a"
FINAL = "801ec26821daab91e2bf83c7db89fad7d906afcc653163ee4b08333295253f22"
STAGES = (("modeling",modeling_review),("programs",program_review),("theorems",theorem_review),
          ("algorithms",algorithm_review),("synthesis",synthesis_review),
          ("joint",joint_review),("protocol",protocol_review))


def inspect(root,stage,pin):
    return evaluate(argparse.Namespace(op="inspect",template=False,rerun=None,repaired=None,task_repair=None,
                    client_repair=(str(BASE),RECEIPT),task_runs=(str(BASE/"tasks.zip"),TASKS),
                    regression=(str(root/"regression.json"),REGRESSION),audit_log=(str(root/"events.jsonl"),HEAD),
                    runner_id=RUNNER,review=(str(root/("full-"+stage+".json")),pin)))


def validate_file(path,value):
    raw = (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf8")
    pin = decision.digest(raw)
    same(decision._read(path,pin),value,path.name)
    return pin


def reconstruct(root,report):
    """Rebuild each extension in order from the independently inspected safety inputs."""
    same(report["review_sha256"],SAFETY,"safety review")
    require(report["items"]["regression"]["status"]=="PASSED","missing regression")
    sheet = decision._read(root/"full-safety.json",SAFETY)
    same(sheet["binding"],report["binding"],"wrong regression scope")
    layer_review.rebuild(root,sheet)
    path = root/"full-layers.observations.json"
    record = decision._read(path,decision.digest(path.read_bytes()))
    same(record["binding"],report["binding"],"layer scope")
    same(record["safety_review"],SAFETY,"layer predecessor")
    same(record["criteria"],report["criteria"]["layers"],"layer criteria")
    results = layer_review.assess(report,record["checks"])
    same(results,record["results"],"layer decisions")
    sheet = layer_review.ledger(sheet,results,path,decision.digest(path.read_bytes()))
    prior = validate_file(root/"full-layers.json",sheet)
    for name,spec in STAGES:
        # All groups own disjoint slots. populate checks that every slot is still empty.
        context = dict(report,review_sha256=prior)
        path = root/("full-"+name+".observations.json")
        pin = decision.digest(path.read_bytes())
        if spec is modeling_review:
            sheet = modeling_review.populate(sheet,context,path,pin)
        else:
            sheet = criteria_review.populate(spec,sheet,context,path,pin)
        prior = validate_file(root/("full-"+name+".json"),sheet)
        if spec is theorem_review:
            replay = decision._read(root/"full-lean-replay.json","73f07ca64429d22c6b33f99e5e787677b3767dacae0aba0411fe2ad05481c40e")
            same([replay["record"],replay["status"],len(replay["axioms"])],
                 [pin,"kernel_checked",43],"independent Lean replay")
    same(prior,FINAL,"final partial review")


def unpack(raw,root):
    # Only the exact archive registered outside the bundle can be opened.
    same(decision.digest(raw),ARCHIVE,"unexpected review archive")
    with ZipFile(BytesIO(raw)) as z:
        require(len(set(z.namelist()))==len(z.namelist()),"duplicate evidence")
        for name in z.namelist():
            require((root/name).resolve().is_relative_to(root.resolve()),"invalid review path")
        z.extractall(root)


def replay():
    with TemporaryDirectory(prefix="m1-bound-") as tmp:
        root = Path(tmp)
        unpack((BASE/"review.zip").read_bytes(),root)
        report = inspect(root,"safety",SAFETY)
        reconstruct(root,report)
        return inspect(root,STAGES[-1][0],FINAL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args = parser.parse_args()
    result = replay()
    pin = layer_review.write(args.output,result)
    print(json.dumps(dict(status=result["status"],counts=result["counts"],safety=result["safety"],
                          verdict_sha256=pin,acceptance="open")))


if __name__=="__main__":
    main()
