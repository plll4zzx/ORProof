"""Compare allocation formulations or independently replay a saved flow bundle."""
import argparse
import json
import sys

from core.math import Diagnostic, fields, load
from library.allocation.data import snapshot
from library.allocation.model import enumerate_allocations, formulate


def analyze(spec, case, *, evidence=None, limit=100000):
    s = snapshot(spec, case)
    forms, exact, relaxed = formulate(s)
    root = exact.form.root
    replay = evidence is not None
    if not replay:
        evidence = dict(flow=exact.candidate(), no_deadline=relaxed.candidate())
    fields(evidence, "/evidence", ("flow", "no_deadline"))
    exact_report = exact.replay(evidence["flow"])
    relaxed_report = relaxed.replay(evidence["no_deadline"])
    direct = (dict(status="unknown", reason="replay_without_search") if replay
              else enumerate_allocations(root, limit))
    if (direct["status"] != "unknown" and
            (direct["status"] != exact_report["original_status"] or
             direct["score"] != exact_report.get("lower"))):
        raise Diagnostic("E_DISAGREEMENT", "/flow", direct, exact_report)
    if (exact_report["original_status"] == "optimal" and
            ("lower" not in relaxed_report or relaxed_report["lower"] > exact_report["lower"])):
        raise Diagnostic("E_DISAGREEMENT", "/no_deadline", "valid lower bound", relaxed_report)
    return dict(schema="orproof.allocation-report.v1", case=case, snapshot=s.id, root=root.id,
                status=exact_report["original_status"], scope="snapshot", release="withheld",
                provenance=spec["provenance"], units=spec["units"],
                pending_purchase=s.proposal, parent=s.parent,
                unconfirmed=[r.key for r in s.rules if r.approval == "unconfirmed"],
                formulations={k: v.trace() for k, v in forms.items()},
                allocation=direct, flow=exact_report, no_deadline=relaxed_report, evidence=evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task")
    parser.add_argument("--case", required=True)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--replay", help="Existing report. Recompute models and use only its evidence.")
    args = parser.parse_args()
    try:
        spec = load(args.task)
        evidence = None
        if args.replay:
            saved = load(args.replay)
            if type(saved) is not dict or type(saved.get("evidence")) is not dict:
                raise Diagnostic("E_EVIDENCE", "/evidence", "flow evidence", "missing")
            evidence = saved["evidence"]
        report = analyze(spec, args.case, evidence=evidence, limit=args.limit)
    except Diagnostic as exc:
        report = dict(status="invalid", diagnostic=exc.record())
    except (OSError, UnicodeError) as exc:
        report = dict(status="invalid", diagnostic=dict(code="E_FILE", reason=str(exc)))
    print(json.dumps(report, indent=2))
    return int(report["status"] == "invalid")


if __name__ == "__main__":
    sys.exit(main())
