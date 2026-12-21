"""Extend the registered M1 sheet with separately pinned observations and replay the inspector."""
import argparse
from copy import deepcopy
from pathlib import Path

from . import bound_review as bound, criteria_review, criteria_tests, dispatch_review, library_review
from .acceptance import decision, migration
from .acceptance.oracle import require
from .layer_review import same, write

BASE = bound.BASE/"close-01"
STAGES = (
    ("events",dispatch_review,"d0206d42201416bddca1663e7a7c4fa6de161e247e8eff474b269df5e9375b72",
     "7ca983f64456dc3cab5184581a87215c8946bc3da1b54e9c5006e69875b9221c"),
    ("library",library_review,"876da2d4f67e47f46ea85b75a0d9ae97d194d6e52677f74d818a825b5b271007",
     "1bdf727adf058e01fcf804c13ca10fb28d7ee71293b5c5a7e9736f637ede6fad"),
)
FAILURE = "e020b95bb9a77682610e03b9bebe0182a224ce1c634d0f0fb50049ea26b2bf70"


def copy_record(root, name, pin):
    path = root/name
    raw = (BASE/name).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),pin,name)
    with path.open("xb") as out:
        out.write(raw)
    return path


def failure(root, report, sheet):
    """Retain the failed mixed run even when its three unaffected groups pass separately."""
    path = copy_record(root,"transfer-tests.json",FAILURE)
    data = decision._read(path,FAILURE)
    result = data["result"]
    groups = criteria_tests.groups(report["criteria"]["requirements"],(*library_review.ITEMS,"R34"))
    same(data["groups"],groups,"failed run coverage")
    same([data["commit"],data["checker"],result["version"],result["status"],result["ran"]],
         [migration.CLIENT_FIX,criteria_tests.checker(),report["binding"]["version"],"failed",
          len(criteria_tests.names(groups))],"failed run binding")
    failed = sorted(k for k,v in result["tests"].items() if v!="passed")
    require(failed and set(failed)<=set(groups["R34"]) and
            sorted(result["tests"])==criteria_tests.names(groups),"unaccounted failure")
    same(sheet["items"]["R34"],dict(status="PENDING",reason=""),"reviewed R34")
    row = dict(status="FAILED",reason="macOS 登记用例未全部通过，详见混合运行原始记录",
               reviewer="checks.close_review",scope="冻结版协同求解登记用例",trust="本机 Python 测试运行器",
               artifacts=[dict(file=path.name,sha256=FAILURE)],
               observations=dict(registered=dict(command="python -B -m checks.criteria_tests --items R19 Q05 R31 R34",
                                                  input=migration.CLIENT_FIX,expected="all passed",
                                                  actual=", ".join(failed),artifact=FAILURE)))
    decision._check_item(root.resolve(),"R34",report["items"]["R34"],row)
    extended = deepcopy(sheet)
    extended["items"]["R34"] = row
    return extended


def rebuild(root, report):
    same(report["review_sha256"],bound.FINAL,"prior ledger")
    require(report["items"]["regression"]["status"]=="PASSED","missing frozen regression")
    sheet = decision._read(root/"full-protocol.json",bound.FINAL)
    prior = bound.FINAL
    for name,spec,pin,expected in STAGES:
        path = copy_record(root,"full-"+name+".observations.json",pin)
        sheet = criteria_review.populate(spec,sheet,dict(report,review_sha256=prior),path,pin)
        prior = write(root/("full-"+name+".json"),sheet)
        same(prior,expected,name+" sheet")
    return failure(root,report,sheet)


def replay(root):
    root.mkdir()
    bound.unpack((bound.BASE/"review.zip").read_bytes(),root)
    report = bound.inspect(root,"protocol",bound.FINAL)
    sheet = rebuild(root,report)
    pin = write(root/"full-close.json",sheet)
    result = bound.inspect(root,"close",pin)
    same(result["binding"],report["binding"],"candidate identity")
    for key,row in report["items"].items():
        if sheet["items"].get(key,{}).get("status")=="PENDING" or row["status"]!="PENDING":
            same(result["items"][key]["status"],row["status"],"unexpected change "+key)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory",type=Path,required=True)
    args = parser.parse_args()
    result = replay(args.directory)
    pin = write(args.directory/"verdict.json",result)
    print(result["status"],result["counts"],result["review_sha256"],pin)
    return int(result["status"]!="PASSED")


if __name__ == "__main__":
    raise SystemExit(main())
