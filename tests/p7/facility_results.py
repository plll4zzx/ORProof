"""Compare exact, reproducible outcomes after fresh replay. Timing is deliberately excluded."""
import argparse
import json
from pathlib import Path
import sys

from core.math import identity, load
from tests.p7.evidence import compare, require
from tests.p7.facility import parse
from tests.p7.facility_holdout import evaluate
from tests.p7.facility_merge import merge_pair
from tests.p7.unweighted import ROOT

ARCHIVE = ROOT/"tests/p7/receipts/facility-evaluation.json"


def compact(merged):
    return {k:merged[k] for k in ("status","lower","upper","gap","providers","usage")} | {
        "decision":identity("point",merged["decision"])}


def summary(merged, evaluation):
    study = evaluation["comparison"]
    return dict(schema="orproof.facility-evaluation-summary.v1",
                post_hoc=dict(id=merged["id"], phase=merged["phase"], usage=merged["usage"],
                              cases={name:compact(row) for name,row in merged["cases"].items()}),
                evaluation=dict(id=evaluation["evidence"],scope=evaluation["scope"],
                                summary=study["summary"],
                                cases={name:{key:compact(row["merge"]) for key,row in case.items()}
                                       for name,case in study["runs"].items()}))


def audit(folder):
    comparison = load(folder/"paired-location-results.json")
    holdout = load(folder/"b05-holdout-results.json")
    require(type(holdout) is dict and type(comparison) is dict,"/study","missing full reports")
    merged = merge_pair(folder,comparison)
    evaluated = evaluate(folder,holdout)
    for name in evaluated["comparison"]["runs"]:
        control = dict(parse((folder/(name[:-1]+"1.txt")).read_bytes()).parameters)
        changed = dict(parse((folder/(name+".txt")).read_bytes()).parameters)
        require({k for k,v in changed.items() if v != control[k]}=={"fixed"},
                "/split/"+name,"expected only the opening charges to differ")
    result = summary(merged,evaluated)
    compare(load(ARCHIVE),result,"/archive")
    return dict(status="matched",merged=result["post_hoc"]["id"],
                evaluation=result["evaluation"]["id"],ranking=result["evaluation"]["summary"]["leaders"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(audit(args.folder)))
    except (ValueError,OSError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
