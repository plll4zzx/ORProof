"""Compatibility CLI retaining the original bounded expansion experiment."""
import argparse
from pathlib import Path

from orproof.driver import ROOT, kernel, study as session
from orproof.inline import DEPTH
from tests.p7.m4_close import inventory


def study(raw,source,out,depth=DEPTH):
    inventory()
    return session(raw,source,out,depth if raw is not None else None,action="prove" if raw is not None else "lemmas")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--task",type=Path)
    mode.add_argument("--lemmas-only",action="store_true")
    for key in ("program","output"):
        parser.add_argument("--"+key,type=Path,required=True)
    parser.add_argument("--depth",type=int,default=DEPTH)
    args = parser.parse_args()
    report = study(args.task.read_bytes() if args.task else None,args.program.read_text(encoding="utf8"),args.output,args.depth)
    print(report.get("issue",report["status"]))
    return 0 if report["status"] in ("instance_checked","lemmas_checked") else 2


if __name__=="__main__":
    raise SystemExit(main())
