"""B05 exchange of whole-tree bounds and feasible solutions on a fixed roster."""
import argparse
import json
from pathlib import Path
import sys

from checks.freeze import verify
from core.math import identity, load, scalar
from tests.p7 import facility_pair
from tests.p7.bounds import Fact, combine
from tests.p7.evidence import compare, require
from tests.p7.facility import parse, study
from tests.p7.unweighted import PIN

TWICE = {"reference":"optimum", "tolerance":1}


def fact(trial):
    """Use only full, recomputed flow reports. Never promote an individual node."""
    count = len(trial["nodes"])
    return Fact(trial["scope"]["instance"], count, count, trial["lower"], trial["decision"],
                trial["status"] == "infeasible")


def exchange(raw, limits, reports, limit, *, saved=None):
    """Public synthetic and fixed-budget entry. All input evidence is independently replayed."""
    def verifier(rule):
        def check(payload):
            require(type(payload) is dict, "/attempts/"+rule, "missing flow report")
            return fact(study(raw, limits[rule], payload, rule=rule))
        return check

    return combine(parse(raw), TWICE, dict(metric="flow_nodes", limit=limit),
                   {rule:verifier(rule) for rule in limits}, reports, saved=saved)


def merge_pair(folder, reports, *, saved=None):
    """Retroactive combination charges both complete runs, including both root nodes."""
    require(type(reports) is dict, "/pair", "missing original comparison")
    before = verify(expect=PIN)
    require(before["status"] == "unchanged", "/source", "core drift")
    checked = facility_pair.evaluate(folder, reports)
    spec, roster = facility_pair.inputs(folder)
    trials = checked["result"]["trials"]
    limit = (1 + 2*spec["max_splits"])*len(spec["rules"])
    combined = {}

    def accepted(expected):
        # A full replay ran above, including every node, decision and original scope.
        def check(payload):
            compare(payload, expected, "/checked")
            return fact(expected)
        return check

    for name,raw in roster.items():
        verifiers = {rule:accepted(trials[rule][name]) for rule in spec["rules"]}
        payloads = {rule:reports["result"]["trials"][rule][name] for rule in spec["rules"]}
        combined[name] = combine(parse(raw), TWICE, dict(metric="flow_nodes", limit=limit),
                                 verifiers, payloads)
    result = dict(schema="orproof.facility-merge.v1", evidence=checked["evidence"],
                  phase="post_hoc_two_runs", single_run_comparison=False, cases=combined,
                  usage={k:sum(m["usage"][k] for m in combined.values()) for k in ("work","checks")},
                  narrower_than_both=[], exact=[])
    for name,merged in combined.items():
        if merged["status"] == "optimal":
            result["exact"].append(name)
        if merged["gap"] is not None:
            gaps = checked["result"]["summary"]["gaps"][name]
            if all(scalar("Rat", merged["gap"], "/gap") < scalar("Rat", g, "/gap") for g in gaps.values()):
                result["narrower_than_both"].append(name)
    result["id"] = identity("facility-merge", result)
    require(before["current"] == verify(expect=PIN)["current"], "/source", "source changed during run")
    if saved is not None:
        compare(saved, result, "/receipt")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("comparison", type=Path)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    try:
        receipt = load(args.replay) if args.replay else None
        require(not args.replay or type(receipt) is dict, "/receipt", "expected a merge receipt")
        result = merge_pair(args.folder, load(args.comparison), saved=receipt)
        print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    except (ValueError, OSError) as exc:
        print(json.dumps(dict(status="rejected", reason=str(exc))))
        sys.exit(2)
