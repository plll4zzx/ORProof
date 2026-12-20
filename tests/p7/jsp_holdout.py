"""One public holdout evaluation. Selection verification precedes opening any case."""
import argparse
from core.synthesis.rounds import Round
import json
from pathlib import Path
from time import perf_counter

from checks.freeze import verify
from core.math import identity, load
from tests.p7 import relocation
from tests.p7.dispatch_search import (GROUPS, POLICY, PROGRAMS, WINNER, bound_proof, measure,
                                      verify_selection)
from tests.p7.evidence import compare, read_report, require
from tests.p7.jobs import J, MANIFEST, PIN, ROOT, read_fixture
from tests.p7.jsp_replay import RECEIPTS

SELECTION = "31d624b07f5a20047ecc885e678570f5b9ffa476ee377ca438a8df48775bbaff"
SPLIT = "0df7c477b5ee6ef4f501f47567c5db8d43371b19a586fe61eb8949b1c94f7461"


def normalized(data):
    """Ignore source name, spacing, machine inverse and permutation of identical-role jobs."""
    width = data["machines"]
    ops = list(zip(data["device"], data["duration"]))
    rows = sorted(ops[i:i+width] for i in range(0, len(ops), width))
    return identity("jsp-operation-rows", rows)


def check_split(development, held_out):
    seen_blobs, seen_tasks = set(), set()
    for label, blob, data in (*development, *held_out):
        key = normalized(data)
        require(blob not in seen_blobs and key not in seen_tasks, "/split/"+label,
                "repeated content or normalized problem")
        seen_blobs.add(blob)
        seen_tasks.add(key)


def open_cases(manifest):
    require(identity("jsp-holdout", manifest) == SPLIT, "/split", "unregistered test inputs")
    compare(manifest["revision"], MANIFEST["revision"], "/revision")
    compare([row["id"] for row in manifest["instances"]], POLICY["evaluation"], "/evaluation")
    dev = [(row["id"], row["blob"], read_fixture(row)) for row in MANIFEST["instances"]]
    cases = [(row["id"], row["blob"], read_fixture(row)) for row in manifest["instances"]]
    check_split(dev, cases)
    for (name, _, data), (_, _, reference) in zip(cases, dev):
        require((data["jobs"], data["machines"]) == (reference["jobs"], reference["machines"]),
                "/shape/"+name, "stratum changed")
    return cases


def paired(control, contender):
    require(set(control) == set(contender), "/pairs", "missing result")
    def successful(runs):
        return {key for key,value in runs.items() if value["status"] == "within_bound"}
    left, right = successful(control), successful(contender)
    both = sorted(left & right)
    changes = {name: dict(makespan=contender[name]["makespan"]-control[name]["makespan"],
                          reads=contender[name]["counts"]["reads"]-control[name]["counts"]["reads"])
               for name in both}

    delta = [v["makespan"] for v in changes.values()]
    reads = [v["reads"] for v in changes.values()]
    outcome = "no_common_success"
    if len(left) != len(right):
        outcome = "better" if len(right) > len(left) else "worse"
    elif both:
        rank = (sum(delta), sum(reads))
        outcome = "better" if rank < (0,0) else "worse" if rank > (0,0) else "tie"
    return dict(control_only=sorted(left-right), candidate_only=sorted(right-left),
                neither=sorted(set(control)-(left|right)), paired=changes, result=outcome,
                sum_delta=sum(delta) if both else None, sum_reads=sum(reads) if both else None,
                improved=sum(d < 0 for d in delta), equal=delta.count(0), degraded=sum(d > 0 for d in delta),
                maximum_degradation=max([0]+delta) if both else None)


class Holdout:
    scope = dict(selection=SELECTION, split=SPLIT, policy=POLICY)

    def __init__(self):
        self.elapsed = {}

    def freeze(self, saved=None):
        selected, digest = read_report(RECEIPTS/"jsp-selection.json")
        winners = verify_selection(selected, SELECTION)
        frozen = verify(expect=PIN)
        require(frozen["status"] == "unchanged", "/source", "core changed")
        programs = {**PROGRAMS, "budgeted":WINNER, **winners}
        extensions = frozen["additions"] if saved is None else saved["extensions"]
        # The same historical selection can seed a new evaluation.
        baseline = PIN
        anchor = "tests/p7/unweighted.py"
        if saved is not None and extensions.get(anchor) == selected["selection"]["extensions"][anchor]:
            baseline = selected["selection"]["core"]
        for name, entry in extensions.items():
            relocation.check_extension(frozen, name, entry, baseline, "/extensions/")
        decision = dict(selection=SELECTION, split=SPLIT, receipt=digest, extensions=extensions,
                        selected={k:v.id for k,v in programs.items()}, outcome="frozen")
        decision["id"] = identity("jsp-evaluation", decision)
        if saved is not None:
            compare(saved, decision, "/decision")
        return decision, programs

    def inputs(self, manifest):
        return open_cases(manifest)

    def _evaluate(self, frozen, programs, cases, *, mapping=None):
        start_source = verify(expect=PIN)["current"]
        winners = [g for g in GROUPS if g in programs]
        runs = {}
        for label, program in programs.items():
            start = perf_counter()
            rows = {}
            for name, _, data in cases:
                proof = bound_proof(data, True)
                record = measure(data, program, proof, mapping=mapping)
                rows[name] = dict(record, certificate=proof["checked"]["certificate"])
            runs[label] = rows
            self.elapsed[label] = perf_counter()-start
        require(verify(expect=PIN)["current"] == start_source, "/source", "source changed during run")
        totals = {label: dict(passed=sum(r["status"] == "within_bound" for r in rows.values()),
                              incomplete=[k for k,v in rows.items() if v["status"] == "incomplete"],
                              total=len(rows)) for label, rows in runs.items()}
        comparisons = {left+"->"+right: paired(runs[left], runs[right])
                       for left in ("cyclic", "earliest", "budgeted", "template")
                       for right in winners if left != right and left in runs}
        return dict(schema="orproof.jsp-holdout.v1", scope="public_held_out", blind=False,
                    selection=SELECTION, receipt=frozen["receipt"], split=SPLIT, freeze=frozen["id"],
                    inputs=load(J/"holdout.json"), status="evaluated",
                    events=["selection_verified", "holdout_opened", "evaluation_closed"],
                    references="not_used", program_family="open", algorithm_discovery=False,
                    missing_winner=[g for g in GROUPS if g not in winners],
                    runs=runs, totals=totals, comparisons=comparisons)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    host = Holdout()
    db = ROOT/".tools"/"jsp-holdout.sqlite"
    db.parent.mkdir(exist_ok=True)
    study = Round(db, "jsp-public-v1", host)
    with args.output.open("x", encoding="utf8", newline="\n") as stream:
        result = study.replay() if args.replay else study.start(lambda: load(J/"holdout.json"))
        json.dump(result, stream, sort_keys=True, separators=(",", ":"))
        stream.write("\n")
    print(json.dumps(dict(totals=result["evaluation"]["totals"], seconds=host.elapsed), sort_keys=True))


if __name__ == "__main__":
    main()
