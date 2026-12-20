"""Rebuild public training and holdout records offline without reopening selection."""
import json

from checks.freeze import verify
from core.math import identity
from core.synthesis.rounds import REPORT
from tests.p7.dispatch_search import GROUPS, MANIFEST, PIN, read_fixture, search, verify_selection
from tests.p7.evidence import compare, read_report, require
from tests.p7.jsp_holdout import Holdout, RECEIPTS, SELECTION

ARCHIVE = "2d1360833ce3a36440eab6d07d94511b3f075baacb731d02dfe4148654ac04b7"


def check_round(archive):
    """Verify the recorded host scope and pin before considering any recorded claims."""
    require(identity("jsp-round-archive", archive) == ARCHIVE, "/round", "unknown archive")
    host = Holdout()
    frozen, programs = host.freeze(archive["freeze"])
    require(archive["scope"] == identity(REPORT, ["jsp-public-v1", host.scope]),
            "/scope", "evaluation scope mismatch")
    return host, frozen, programs


def audit():
    before = verify(expect=PIN)
    record, _ = read_report(RECEIPTS/"jsp-selection.json")
    verify_selection(record, SELECTION)
    # Build every group from the development fixtures, not from a proposed patch or leaderboard.
    dev = {row["id"]:read_fixture(row) for row in MANIFEST["instances"]}
    for group in GROUPS:
        expected, _ = search(group, dev)
        compare(record["selection"]["groups"][group], expected, "/training/"+group)

    archive, digest = read_report(RECEIPTS/"jsp-holdout.json")
    host, decision, programs = check_round(archive)
    actual = archive["evaluation"]
    cases = host.inputs(actual["inputs"])
    rebuilt = host._evaluate(decision, programs, cases)
    compare(actual, rebuilt, "/evaluation")
    require(verify(expect=PIN)["current"] == before["current"], "/source", "drift during audit")
    return dict(status="recomputed", selection=SELECTION, archive=digest,
                trials=sum(len(item["trials"]) for item in record["selection"]["groups"].values()),
                totals=rebuilt["totals"], comparisons=rebuilt["comparisons"], family="open",
                access="public_not_blind", original_timings="not_verified")


if __name__ == "__main__":
    print(json.dumps(audit(), sort_keys=True, separators=(",", ":")))
