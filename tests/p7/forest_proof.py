"""Verify the concrete UFL assignments in Lean. No inference of global bounds from feasibility."""
import argparse
import json
from pathlib import Path
import sys

from checks.freeze import verify
from core.math import identity, load
from tests.p7.evidence import compare, require
from tests.p7.forest_holdout import INPUTS, LOCK, RECEIPTS, inputs, locked, protocol
from tests.p7.unit_location import certify
from tests.p7.unweighted import PIN


def points(name,archive,plans):
    require(type(archive) is dict and type(archive.get("trials")) is dict
            and set(archive["trials"])==set(plans),"/trials/"+name,"incomplete attempts")
    body,trials = archive["body"],archive["trials"]
    require(identity("forest-trials",trials)==body["evidence"],"/evidence","different attempts")
    result = {}
    for label,plan in plans.items():
        trial = trials[label]
        compare(trial["scope"]["plan"],plan,"/plan/"+label)
        point = trial["merge"]["decision"]
        compare(identity("point",point),body["rows"][label]["assignment"],"/assignment/"+label)
        result[label] = point
    return result


def prove(name,data,plans,archive):
    decisions = points(name,archive,plans)
    proof = certify(data,decisions)
    for label,claim in proof["scope"]["claims"].items():
        compare(claim["value"],archive["body"]["rows"][label]["upper"],"/upper/"+label)
    return dict(body=identity("forest-case",archive["body"]),lean=proof)


def bind(evaluation,proofs):
    summary = evaluation["proof"]
    require(evaluation["id"]==identity("forest-evaluation",summary),"/evaluation","wrong identity")
    require(summary["scope"]["training"]==LOCK and summary["scope"]["inputs"]==INPUTS,
            "/evaluation","wrong training or inputs")
    groups = protocol()["evaluation"]["groups"]
    require(set(proofs)==set(summary["cases"])==set(groups),"/groups","incomplete results")
    for name,item in proofs.items():
        compare(item["body"],identity("forest-case",summary["cases"][name]),"/cases/"+name)
    return dict(evaluation=evaluation["id"],proofs=proofs)


def audit(folder,archive):
    before = verify(expect=PIN)
    require(before["status"]=="unchanged","/source","frozen core changed")
    plans,seen = locked()
    evaluation = load(RECEIPTS/"forest-evaluation.json")
    results = {}
    for name,(_,data) in inputs(folder,seen).items():
        report = load(archive/(name+".json"))
        compare(report["body"],evaluation["proof"]["cases"][name],"/case/"+name)
        results[name] = prove(name,data,plans,report)
    require(before["current"]==verify(expect=PIN)["current"],"/source","source drift")
    receipt = bind(evaluation,results)
    compare(load(RECEIPTS/"unit-assignments.json"),receipt,"/lean")
    return dict(status="matched",evaluation=receipt["evaluation"],
                assignments=sum(len(r["lean"]["scope"]["claims"]) for r in results.values()),
                global_lower="external_premise")


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folder",type=Path)
    cli.add_argument("archive",type=Path)
    args = cli.parse_args()
    try:
        print(json.dumps(audit(args.folder,args.archive)))
    except (ValueError,OSError,KeyError,TypeError) as exc:
        print(json.dumps(dict(status="rejected",reason=str(exc))))
        sys.exit(2)
