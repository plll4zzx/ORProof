"""Rebuild the second M1 supplement. Preserve all unrun and failed registered cases."""
import argparse
from copy import deepcopy
from pathlib import Path

from . import (bound_review as bound, business_review, close_review, criteria_review,
               criteria_tests, delivery_review, scale_review)
from .acceptance import decision, migration
from .acceptance.oracle import require
from .layer_review import same, write

BASE = bound.BASE/"close-02"
PRIOR = "a566371537e2030942df4f4da7362261fc5e6012d9d4d180d14d4abff04048e8"
STAGES = (
    ("business",business_review,"0ec7b42ed8517fc6b07da7cd442baf4809ba19cbf16adae12f8f002caa35d13f",
     "beda6636151cb6983f4b0119e8798c7944986d4d6c8361ff30b9af3afc80d809"),
    ("delivery",delivery_review,"316e712fbfe25c80cbb64f94164fe850879168ad414575129fbc9dd7be005576",
     "8882a1bc3872d1bf95c05faedbfefcca5a3c750fd58a65f157df0149b43d53ef"),
    ("scale",scale_review,"2cb4765d70afc2977b765c3a5142dd85adcbbbe438b6a3bb03ae6aa843315c72",
     "1d943407855b2fab996ace94153ea0c124dcfebcf51beb74a37e0cd6c12801b0"),
)
FAILURES = (
    ("intent","c95521d0ab9db96215b6c0b07f2c318ba5c895775260ca65370ee667b4654e7b","R26 R27 Q02",{"Q02"}),
    ("trust","3fe52b006c240df0a63672dafba82995bc7b454663d100a2a5f4ffe54e6d72ab","Q01 Q03 Q06 P5-06",
     {"Q01","Q03","P5-06"}),
)


def material(root, name, pin):
    raw = (BASE/name).read_bytes().replace(b"\r\n",b"\n")
    same(decision.digest(raw),pin,name)
    path = root/name
    with path.open("xb") as out:
        out.write(raw)
    return path


def failures(report, data, items):
    registry = {**report["criteria"]["requirements"],**report["criteria"]["packages"]}
    groups = criteria_tests.groups(registry,items.split())
    same(data["groups"],groups,"full groups")
    result = data["result"]
    same([data["commit"],data["checker"],result["version"],result["status"]],
         [migration.CLIENT_FIX,criteria_tests.checker(),report["binding"]["version"],"failed"],"run identity")
    tests = result["tests"]
    same(sorted(tests),criteria_tests.names(groups),"case list")
    same(result["ran"],sum(v!="not_run" for v in tests.values()),"case denominator")
    require(set(tests.values())<={"passed","failed","not_run"},"unexpected result")
    bad = {key:{k:tests[k] for k in group if tests[k]!="passed"} for key,group in groups.items()}
    return {k:v for k,v in bad.items() if v}


def rebuild(root, report):
    same(report["review_sha256"],PRIOR,"first supplement")
    sheet = decision._read(root/"full-close.json",PRIOR)
    prior = PRIOR
    for name,spec,pin,expected in STAGES:
        path = material(root,"full-"+name+".observations.json",pin)
        sheet = criteria_review.populate(spec,sheet,dict(report,review_sha256=prior),path,pin)
        prior = write(root/("full-"+name+".json"),sheet)
        same(prior,expected,name+" sheet")
    extended = deepcopy(sheet)
    for name,pin,items,keys in FAILURES:
        path = material(root,name+"-tests.json",pin)
        bad = failures(report,decision._read(path,pin),items)
        require(set(bad)==keys,"missing failure")
        for key,results in bad.items():
            same(extended["items"][key],dict(status="PENDING",reason=""),"existing "+key)
            row = dict(status="FAILED",reason="登记测试初始化出错，回执未能重放" if key=="Q02" else "工作进程用例未通过",
                       reviewer="checks.close_business",scope="冻结版在 macOS 上的登记用例",
                       trust="本机测试运行器，不变更历史解释器或预算",
                       artifacts=[dict(file=path.name,sha256=pin)],
                       observations=dict(registered=dict(command="python -B -m checks.criteria_tests --items "+items,
                                         input=migration.CLIENT_FIX,expected="all passed",artifact=pin,
                                         actual=", ".join(k+" "+v for k,v in results.items()))))
            decision._check_item(root.resolve(),key,report["items"][key],row)
            extended["items"][key] = row
    return extended


def replay(root):
    report = close_review.replay(root)
    sheet = rebuild(root,report)
    pin = write(root/"full-business-review.json",sheet)
    result = bound.inspect(root,"business-review",pin)
    same(result["binding"],report["binding"],"candidate identity")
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
