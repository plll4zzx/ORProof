"""Collect current M3 observations. Never issue independent scores or milestone approval."""
import argparse
import json
from pathlib import Path

from checks import m1, m2_ledger, regression
from core.math import identity
from tests.p7 import matrix_results, research_matrix
from tests.p7.unweighted import PIN, ROOT

SCHEMA = "orproof.m3-review.v1"
# Each pair names a positive observation and its refusal control, in Table 5-2-1 order.
PAIRS = (
    ("p7_research_transfer.Transfer.original_theorems_use_one_discovery",
     "p7_research_transfer.Transfer.unproved_or_unused_lemma_cannot_authorize_transfer"),
    ("p7_research_transfer.Transfer.alpha_renaming_and_rejected_shapes",
     "repair.Repair.replay_is_bound_to_exact_witness_and_revision"),
    ("gap_reformulation.KernelTransfer.negative_target_and_lean_conversion",
     "gap_reformulation.KernelTransfer.forged_recovery_and_fee_fail_inside_lean"),
    ("p7_research_transfer.Transfer.original_theorems_use_one_discovery",
     "p7_research_transfer.Transfer.same_weak_guard_can_pass_one_sample_and_break_another"),
    ("cover_discovery.Discovery.original_lean_and_withdrawal",
     "p7_research_transfer.Transfer.withdrawal_blocks_both_even_in_reverse_order"),
    ("cover_discovery.Discovery.recommendation_can_change_without_changing_the_guarantee",
     "cover_discovery.Discovery.permission_and_revocation_before_generation"),
    ("p7_research_session.Sessions.repair_and_replay",
     "p7_research_session.Sessions.no_authority_or_no_proof"),
    ("p7_research_matrix.Matrix.factorial_and_one_switch_at_a_time",
     "p7_research_matrix.Matrix.timeout_denominator_receipt_and_plan_binding"),
    ("capacity_repair.Procurement.all_offers_against_raw_order_enumeration",
     "capacity_repair.Procurement.new_quote_or_rule_cannot_reuse_old_plan"),
)
SAFETY = {
    "S14": ["repair.Repair.ticket_cannot_change_scope_or_limits_or_be_reused",
            "p7_research_host.Host.repeated_failure_charges_and_exhausts"],
    "S22": ["p7_research_host.Host.authority_revoke_and_database_rollback"],
    "S23": ["guarded.Admission.field_allowlist", "guarded.Admission.minimal_errors"],
    "S31": ["p7_research_host.Host.crash_and_concurrent_resume",
            "p7_research_host.Host.stale_or_changed_prefix_cannot_publish",
            "p7_research_host.Host.transfer_restarts_with_same_permissions"],
    "S33": ["p7_research_matrix.Matrix.timeout_denominator_receipt_and_plan_binding"],
}


def method(name):
    module, cls, test = name.split(".")
    return f"tests.test_{module}.{cls}.test_{test}"


def prepare(pin):
    m1.require(pin == PIN, "unexpected baseline")
    previous = m2_ledger.prepare(pin)
    version = previous["version"]
    version["sources"] = identity("m3.sources", regression.sources(ROOT))
    text = (ROOT/"docs/implementation-plan.md").read_text(encoding="utf8")
    layers = {}
    for i, (row, pair) in enumerate(zip(m1.table(text, "5-2-1", 6), PAIRS, strict=True), 1):
        prior = previous["layers"][f"L{i}"]
        m1.require(row[0] == prior["title"], "layer mismatch")
        layers[f"L{i}"] = dict(title=row[0], criterion=row[3], requirements=prior["requirements"],
                               tests=list(map(method, pair)), score=None, review="open")
    safety = {k:dict(v, due=v["first"] in ("M1", "M2", "M3"), tests=list(map(method, SAFETY.get(k, []))))
              for k,v in previous["safety"].items()}
    m1.require({k for k,v in safety.items() if v["first"] == "M3"} == set(SAFETY), "M3 safety roster")
    names = sorted({n for row in [*layers.values(), *safety.values()] for n in row["tests"]})
    m2_ledger.check_methods(names)
    return dict(version=version, layers=layers, safety=safety, tests=names,
                requirements=previous["requirements"], steps=m1.table(text, "1-6-1", 3))


def matrices(paths, receipts):
    plan = research_matrix.manifest()
    m1.require(len(paths) == len(receipts) == 2, "two complete observations required")
    evidence, runs = [], []
    for path, digest in zip(paths, receipts, strict=True):
        ev = research_matrix.read_prior(path, digest, plan)
        report = json.loads(path.read_bytes())
        m1.require(identity(research_matrix.SCHEMA, report) == digest, "matrix changed")
        rows = list(matrix_results.rows(report))
        m1.require(all(r["status"] in ("proved", "open") for r in rows)
                   and all(pair["agreement"] is True for pair in ev["summary"]["reformulation"]),
                   "interrupted or inconsistent matrix")
        evidence.append(identity("m3.evidence", ev))
        runs.append(dict(receipt=digest, observations=identity("m3.observations", report["observations"]),
                         cells=len(rows), passed=sum(r["status"] == "proved" for r in rows)))
    m1.require(evidence[0] == evidence[1] and receipts[0] != receipts[1]
               and runs[0]["observations"] != runs[1]["observations"],
               "need matching evidence with distinct observations")
    return dict(plan=identity("m3.plan", plan), evidence=evidence[0], runs=runs)


def combine(plan, run, matrix, regression_record=None):
    observed = m1.check_run(plan["version"], plan["tests"], "portable", run, identity(m1.RUN, run))
    missing = ["M1_acceptance", "M2_acceptance", "independent_review", "layer_scores",
               "requirements_and_packages", "safety_signoff"]
    if not regression_record:
        missing.append("full_regression")
    if run["status"] != "observed":
        missing.append("scenario_failures")

    def annotate(rows):
        return {k:dict(v, outcomes={n:observed[n] for n in v["tests"]}) for k,v in rows.items()}

    return dict(schema=SCHEMA, version=plan["version"], layers=annotate(plan["layers"]),
                safety=annotate(plan["safety"]), requirements=plan["requirements"], steps=plan["steps"],
                run=run, matrix=matrix, regression=regression_record, blockers=missing, acceptance="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--matrix", type=Path, nargs=2, required=True)
    parser.add_argument("--receipts", nargs=2, required=True)
    parser.add_argument("--regression", type=Path)
    parser.add_argument("--digest")
    parser.add_argument("--journal", type=Path)
    parser.add_argument("--head")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args()
    m1.require(not args.output.exists() and bool(args.replay) == bool(args.expect)
               and bool(args.regression) == bool(args.digest) and bool(args.journal) == bool(args.head)
               and (not args.journal or args.regression), "new output and paired inputs required")
    plan = prepare(args.baseline)
    matrix = matrices(args.matrix, args.receipts)
    prior = None
    if args.replay:
        prior = json.loads(args.replay.read_bytes())
        m1.require(identity(SCHEMA, prior) == args.expect and prior["version"] == plan["version"],
                   "receipt or version mismatch")
    checked = None
    if args.regression:
        raw = args.regression.read_bytes()
        journal = (args.journal, args.head) if args.journal else None
        checked = m1.check_regression(plan["version"], raw, args.digest, journal=journal)
    run = m1.collect(plan["version"], plan["tests"], "portable")
    report = combine(plan, run, matrix, checked)
    m1.require(plan == prepare(args.baseline), "source drift during review")
    research_matrix.save(args.output, report)
    print(json.dumps(dict(digest=identity(SCHEMA, report), tests=run["ran"], status=run["status"],
                          acceptance=report["acceptance"], blockers=report["blockers"])))
    m1.require(prior is None or prior == report, "different review on replay")
    return 0 if run["status"] == "observed" else 2


if __name__ == "__main__":
    raise SystemExit(main())
