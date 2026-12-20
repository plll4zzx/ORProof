"""Rebuild compact CAP results from local inputs and certificates, without solving."""
import argparse
import json
from pathlib import Path
from subprocess import TimeoutExpired
import sys

from checks.freeze import verify
from core.math import identity, load
from tests.p7 import branch_cover, opening
from tests.p7.evidence import compare, require
from tests.p7.facility_pair import evaluate
from tests.p7.unweighted import PIN, ROOT

ARCHIVE = ROOT/"tests/p7/receipts/facility.json"


def summary(primary, followup, paired, fees, trees):
    def item(trial):
        return dict(lower=trial["lower"], upper=trial["upper"], status=trial["status"],
                    nodes=len(trial["nodes"]), opened=sum(trial["decision"]["active"])
                    if trial["decision"] is not None else None)

    result = paired["result"]
    return dict(schema="orproof.facility-summary.v1",
                cap41=[dict(item(t), subject=identity("facility-flow",t), max_splits=t["scope"]["max_splits"])
                       for t in [primary,followup]],
                paired_evidence=paired["evidence"], paired_scope=paired["scope"],
                paired_summary=result["summary"],
                trials={key:{name:item(t) for name,t in trials.items()}
                        for key,trials in result["trials"].items()},
                opening_targets=[v["target"] for v in fees],
                conditional_cover_targets=[v["target"] for v in trees],
                leaf_checker="python_flow_replay")


def audit(folder, reports):
    before = verify(expect=PIN)
    require(before["status"] == "unchanged", "/source", "core drift")

    def read(name):
        data = load(reports/(name+".json"))
        require(type(data) is dict, "/report/"+name, "expected report object")
        return data

    raw = (folder/"cap41.txt").read_bytes()
    primary, followup = read("cap41-primary"), read("cap41-followup")
    pair = evaluate(folder, read("paired-location-results"))
    fees = [opening.check(raw, report, extended=extra)
            for extra,report in ((False,primary),(True,followup))]
    study = pair["result"]
    spec = study["protocol"]
    trials = [study["trials"][rule][name] for name in spec["inputs"] for rule in spec["rules"]]
    trees = [branch_cover.certify(group) for group in ([primary], [followup], trials)]
    actual = summary(primary, followup, pair, fees, trees)
    compare(load(ARCHIVE), actual, "/archive")
    require(before["current"] == verify(expect=PIN)["current"], "/source", "source changed during run")
    return dict(status="matched", paired_evidence=pair["evidence"],
                conditional_trees=sum(len(r["scopes"]) for r in trees),
                opening_nodes=[len(r["nodes"]) for r in fees],
                leaf_checker=actual["leaf_checker"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--reports", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(audit(args.folder, args.reports or args.folder)))
    except (ValueError, OSError, TimeoutExpired, RuntimeError) as exc:
        print(json.dumps(dict(status="rejected", reason=str(exc))))
        sys.exit(2)
