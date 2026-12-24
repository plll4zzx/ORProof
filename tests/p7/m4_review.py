"""Collect local M4 observations. Independent review and layer scores remain external."""
import argparse
from pathlib import Path

from checks import m1, m2_ledger, packages
from core.math import identity, load
from tests.p7 import m4_benchmark as bench, m4_domains as domains, m4_extensions as extensions
from tests.p7 import m4_transfer as transfer
from tests.p7.research_matrix import check, save
from tests.p7.unweighted import PIN, ROOT

SCHEMA = "orproof.m4.review.v1"
# Explicit evidence anchors. A test is not an independent score.
TESTS = {
    "p7_m4_domains.Domains": "native_recovery dropped_blocks_and_aliases changed_premise_or_solution",
    "p7_m4_transfer.Transfer": "full_box_and_same_policy broken_decisions overlap_and_denominator "
                              "duplicate_timeout_and_version_drift",
    "p7_m4_extensions.Extensions": "research seven_broken_goals reject_drift rename_and_visibility",
    "p7_m4_challenge.Protocol": "order_and_first_attempt all_failures_remain_and_replay "
                                "commitment_and_alias carry_over",
    "p7_m4_challenge.Transfer": "end_to_end wrong_cut_and_feasible_but_expensive "
                                "open_arithmetic_reuses_the_same_claim",
    "p7_m4_scale.Scale": "exhaustive_calibration structure toggles_and_kernel full_denominator "
                         "plan_drift_precedes_execution",
    "p7_unweighted.Unweighted": "exact_and_matching_all_graphs_against_frozen_oracle "
                                "search_preferred_runs_with_universal_proofs bad_guard_repeats_edge_and_breaks_rank",
    "p7_weighted.Weighted": "frozen_weighted_program_and_conditional_rounding "
                            "unweighted_guarantee_fails_on_original_cost",
    "capacity_repair.Procurement": "all_offers_against_raw_order_enumeration "
                                   "new_quote_or_rule_cannot_reuse_old_plan",
}
PAIRS = (
    ("native_recovery", "dropped_blocks_and_aliases"),
    ("full_box_and_same_policy", "broken_decisions"),
    ("native_recovery", "changed_premise_or_solution"),
    ("research", "seven_broken_goals"),
    ("end_to_end", "wrong_cut_and_feasible_but_expensive"),
    ("toggles_and_kernel", "plan_drift_precedes_execution"),
    ("open_arithmetic_reuses_the_same_claim", "commitment_and_alias"),
    ("exhaustive_calibration", "full_denominator"),
    ("all_offers_against_raw_order_enumeration", "new_quote_or_rule_cannot_reuse_old_plan"),
)


def prepare():
    base = m2_ledger.prepare(PIN)
    text = (ROOT/"docs/implementation-plan.md").read_text(encoding="utf8")
    index = {test: f"tests.test_{module}.test_{test}" for module, cases in TESTS.items()
             for test in cases.split()}
    check(len(index) == sum(len(names.split()) for names in TESTS.values()), "ambiguous scenario")
    m2_ledger.check_methods(index.values())
    layers = {}
    for i, (row, pair) in enumerate(zip(m1.table(text, "5-2-1", 6), PAIRS, strict=True), 1):
        prior = base["layers"][f"L{i}"]
        check(row[0] == prior["title"], "layer order")
        layers[f"L{i}"] = dict(title=row[0], criterion=row[4], requirements=prior["requirements"],
                               tests=[index[t] for t in pair], score=None, review="open")
    safety = {k:dict(v, due=v["first"] != "M5") for k, v in base["safety"].items()}
    work = {key:dict(criterion=pos, negative=neg, review="open")
            for table in ("3-3-1", "3-9-1") for key, pos, neg in m1.table(text, table, 3)
            if key.startswith("P7-")}
    check(set(work) == {"P7-01", "P7-02", "P7-03", "P7-04"}, "P7 scope")
    cases = m1.table(text, "6-6-1", 3)
    families = m1.table(text, "6-7-1", 4)
    check(tuple(r[0].split()[0] for r in cases) == transfer.CASES and len(families) == 7, "task scope")
    plans = dict(domains=transfer.manifest(), extensions=extensions.plan(), scale=bench.manifest())
    check(all(p["inventory"] == base["version"]["inventory"] for p in plans.values()), "mixed inventory")
    return dict(schema=SCHEMA, version=base["version"], layers=layers, safety=safety,
                requirements=base["requirements"], packages=work, tests=sorted(index.values()),
                stages=m1.table(text, "1-7-1", 3), cases=cases, families=families, experiments=plans)


def summarize(plan, run, scale, regression=None):
    observed = m1.check_run(plan["version"], plan["tests"], "portable", run, identity(m1.RUN, run))
    blocked = ["M1_M2_M3_signoff", "independent_selection_S32", "P7-04_original_contract",
               "independent_replay", "layer_scores", "safety_signoff", "requirement_and_package_review"]
    if regression is None:
        blocked.append("full_regression")
    if run["status"] != "observed":
        blocked.append("scenario_failures")
    control = plan["experiments"]["scale"]
    check(scale["plan"] == identity(bench.SCHEMA, control), "stale scale plan")
    summary = bench.summarize(control, scale["cells"])
    check(summary == scale["summary"], "altered scale summary")
    if any(s["failures"] for s in summary):
        blocked.append("scale_failures")
    layers = {k:dict(row, outcomes={n:observed[n] for n in row["tests"]})
              for k,row in plan["layers"].items()}
    return dict(layers=layers, blockers=blocked, acceptance="open", regression=regression,
                scale=identity(bench.SCHEMA, scale), summary=summary,
                tests=identity(m1.RUN, run), scenarios=run["status"], passed=list(observed.values()).count("passed"),
                package_gaps=packages.check([t for t,v in observed.items() if v == "passed"], True)["missing"])


def collect(plan, directory, regression=None):
    check(plan == prepare(), "source or plan drift")
    directory.mkdir(parents=True)
    save(directory/"plan.json", plan)
    jobs = plan["experiments"]
    # Run the benchmark separately from the more expensive scenario tests.
    scale_dir = directory/"scale"
    scale_dir.mkdir()
    save(scale_dir/"plan.json", jobs["scale"])
    bench.run(scale_dir, identity(bench.SCHEMA, jobs["scale"]))
    scale = load(scale_dir/"first/report.json")
    domain = domains.collect(jobs["domains"], directory/"domains")
    save(directory/"domains/report.json", domain)
    ext = extensions.run(identity(extensions.SCHEMA, jobs["extensions"]), directory/"extensions")
    run = m1.collect(plan["version"], plan["tests"], "portable")
    save(directory/"scenarios.json", run)
    report = summarize(plan, run, scale, regression)
    report.update(schema=SCHEMA, plan=identity(SCHEMA, plan), version=plan["version"],
                  domains=identity(domains.SCHEMA, domain), extensions=ext)
    check(plan == prepare(), "changed during review")
    save(directory/"report.json", report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--regression", type=Path)
    parser.add_argument("--digest")
    args = parser.parse_args()
    plan = prepare()
    pin = identity(SCHEMA, plan)
    if not any(vars(args).values()):
        print(pin)
        return 0
    check(args.plan == pin and args.output and bool(args.regression) == bool(args.digest), "review inputs")
    regression = None
    if args.regression:
        regression = m1.check_regression(plan["version"], args.regression.read_bytes(), args.digest)
    report = collect(plan, args.output, regression)
    print(identity(SCHEMA, report), report["acceptance"], report["blockers"])
    return 2 if report["blockers"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
