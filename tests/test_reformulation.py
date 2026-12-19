"""P5-05. Recover a B14 lexicographic guarantee from B04 flow certificates."""
from copy import deepcopy
from dataclasses import replace
import json
from unittest import TestCase
from unittest.mock import patch

from core.knowledge import Catalog
from core.math import Diagnostic, elaborate, load
from formal.allocation import render
from formal.kernel import ROOT, check_module
from frontends.reformulate import EXAMPLES
from library.allocation.data import snapshot
from library.allocation.discovery import LIBRARY, compare, discover
from library.allocation.model import enumerate_allocations
from library.allocation.rewrite import construct
from library.allocation.structure import Opening, analyze, source
from library.flow import verify

TASK = load(EXAMPLES / "task.json")
OPEN = load(EXAMPLES / "opening.json")
S = snapshot(TASK, "repair2")
FEE = Opening.read(S, OPEN)
C = Catalog(load(LIBRARY))


def node(report, name):
    return report["search"]["nodes"]["apply/" + name]


def flow(report, name):
    return node(report, name+".flow")["evidence"]


def model(s, name, fee=None, restrict=None):
    return construct(s, source(s, fee), fee, name, restrict)


class AllocationStructure(TestCase):
    def test_normalized_rows_and_untreated_coupling(self):
        root = source(S)
        p = root.instance.problem
        def change(rows):
            return replace(root, instance=replace(root.instance, problem=replace(p, constraints=rows)))
        reordered = change(tuple(reversed(p.constraints)))
        archive = discover(S, root=reordered, budget=2)
        self.assertEqual(flow(archive, "unit_flow")["lower"], (14, 2))
        report = archive["structure"]
        self.assertEqual((report["variables"], report["constraints"], report["nonzeros"]), (12, 35, 72))
        self.assertFalse(report["unmatched"])
        extra = elaborate(["<=", ["+", ["at", "x", 0], ["at", "x", 7]], 1],
                          {"x": p.decisions[0].kind}, p.constraints[0].path)
        with self.assertRaisesRegex(Diagnostic, "E_SUPPORT"):
            discover(S, root=change((extra, *p.constraints[1:])))
        # A duplicate path must not mask additional constraints.
        with self.assertRaisesRegex(Diagnostic, "E_TRACE"):
            analyze(S, change((*p.constraints, extra)))

    def test_cost_domain_and_secondary_are_obligations(self):
        root = source(S)
        p = root.instance.problem
        def alter(**changes):
            return replace(root, instance=replace(root.instance, problem=replace(p, **changes)))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            analyze(S, alter(decisions=(replace(p.decisions[0], domain=(0, 1)),)))
        with self.assertRaisesRegex(Diagnostic, "E_OBJECTIVE_MAP"):
            analyze(S, alter(objective=elaborate(0, {}, "/objective")))
        with self.assertRaisesRegex(Diagnostic, "E_OBJECTIVE_MAP"):
            analyze(S, replace(root, secondary=(elaborate(0, {}, "/secondary/0"),)))

    def test_opening_binding(self):
        for edits, error in ((dict(amount=-1), "E_RANGE"), (dict(amount=True), "E_TYPE"),
                             (dict(bucket="absent"), "E_LABEL"), (dict(unit="CNY/piece"), "E_UNIT"),
                             (dict(proved=True), "E_UNKNOWN")):
            with self.subTest(edits=edits), self.assertRaisesRegex(Diagnostic, error):
                discover(S, opening=dict(OPEN, **edits))
        with self.assertRaisesRegex(Diagnostic, "E_METHOD"):
            model(S, "unit_flow", FEE)
        with self.assertRaisesRegex(Diagnostic, "E_OBJECTIVE_MAP"):
            analyze(S, source(S, FEE), replace(FEE, amount=1))


class Recovery(TestCase):
    def test_b04_matches_b14_on_all_scenarios(self):
        for case in TASK["scenarios"]:
            s = snapshot(TASK, case)
            for name, fee in (("unit_flow", None), ("split_activation", FEE)):
                with self.subTest(case=case, method=name):
                    plan = model(s, name, fee)
                    direct = enumerate_allocations(plan.form.root)
                    cert = plan.propose(C)
                    result = plan.replay(C, cert)
                    self.assertEqual(result["original_status"], direct["status"])
                    self.assertEqual(result["lower"], direct["score"])
                    for b in plan.branches:
                        proof = cert["proofs"][b.label]
                        self.assertEqual(verify(b.network, proof), result["branches"][b.label]["checked"])
                        self.assertEqual(result["branches"][b.label]["match"]["entry"], "residual_flow@1")
            if case == "base":
                self.assertEqual(plan.omitted[0]["reason"], "zero_capacity")
                self.assertEqual(result["upper"], (6, 0))
            if case == "reprice":
                self.assertEqual(result["upper"], (23, 2))  # two units, one opening charge

    def test_opening_can_change_optimal_assignment(self):
        data = deepcopy(TASK)
        data["scenarios"]["repair1"]["price"][-1] = 8
        s = snapshot(data, "repair1")
        prior = model(s, "unit_flow")
        old = prior.replay(C, prior.propose(C))
        revised = model(s, "split_activation", FEE)
        new = revised.replay(C, revised.propose(C))
        self.assertEqual(old["lower"], (12, 1))
        self.assertEqual(revised.form.root.evaluate(old["answer"])["score"], (17, 1))
        self.assertEqual(new["lower"], (13, 1))
        self.assertNotEqual(old["answer"], new["answer"])
        self.assertEqual(enumerate_allocations(revised.form.root)["score"], new["lower"])
        verified = discover(s, opening=OPEN)["search"]["result"]
        self.assertEqual(verified["lower"], (13, 1))
        self.assertEqual(verified["answer"], new["answer"])

    def test_both_branches_required_and_integral(self):
        plan = model(S, "split_activation", FEE)
        proposal = plan.propose(C)
        self.assertEqual(set(proposal["proofs"]), {"open", "closed"})
        del proposal["proofs"]["closed"]
        with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
            plan.replay(C, proposal)
        forged = plan.propose(C)
        forged["proofs"]["open"]["flow"][0] = 1.0
        with self.assertRaisesRegex(Diagnostic, "E_FLOW"):
            plan.replay(C, forged)
        forged = plan.propose(C)
        forged["proofs"]["closed"] = forged["proofs"]["open"]
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            plan.replay(C, forged)

    def test_restriction_cannot_supply_lower_or_infeasible(self):
        for j, upper in ((2, None), (3, (18, 2))):
            restricted = model(S, "restrict_routes", restrict=j)
            with self.assertRaisesRegex(Diagnostic, "E_TRANSFER"):
                restricted.form.require_transfer("lower")
            outcome = restricted.replay(C, restricted.propose(C))
            self.assertEqual(outcome["upper"], upper)
            self.assertIsNone(outcome["lower"])
            self.assertEqual(outcome["original_status"], "unknown" if upper is None else "feasible")

    def test_reuse_network_requires_new_transfer(self):
        old = model(S, "unit_flow")
        dropped = model(S, "omit_activation", FEE)
        self.assertEqual(old.branches, dropped.branches)
        proposal = old.propose(C)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            dropped.replay(C, proposal)
        revised = dropped.replay(C, dict(proposal, formulation=dropped.form.id))
        self.assertEqual(revised["lower"], (14, 2))
        self.assertEqual(revised["upper"], (19, 2))
        self.assertEqual(revised["original_status"], "feasible")


class Discovery(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.new = discover(S, opening=OPEN)

    def test_opening_invalidates_old_cost_proof(self):
        plain = discover(S)
        self.assertEqual(plain["search"]["result"]["lower"], (14, 2))
        self.assertEqual(self.new["search"]["result"]["lower"], (19, 2))
        self.assertEqual(self.new["best"], "apply/split_activation")
        self.assertEqual(self.new["release"], "withheld")
        self.assertIn("originalOptimal", self.new["search"]["result"]["kernel"]["axioms"])
        self.assertEqual(plain["structure"]["matrix"], self.new["structure"]["matrix"])
        self.assertNotEqual(plain["scope"], self.new["scope"])
        old = next(m for m in self.new["matches"] if m["entry"] == "unit_flow@1")
        self.assertEqual(old["outstanding"], [["linear_total", self.new["scope"]["root"]]])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            discover(S, opening=OPEN, saved=plain)
        self.assertEqual(node(self.new, "omit_activation")["status"], "rejected")

    def test_relaxation_rechecks_original_lower(self):
        report = discover(S, opening=OPEN, goal="lower", withdraw=["split_activation@1"])
        self.assertEqual(report["best"], "apply/omit_activation")
        result = report["search"]["result"]
        self.assertIn("originalLower", result["kernel"]["axioms"])
        self.assertEqual(result["lower"], (14, 2))
        self.assertIsNone(result["answer"])
        self.assertEqual(flow(report, "omit_activation"), flow(self.new, "omit_activation"))
        lost = discover(S, opening=OPEN, withdraw=["residual_flow@1"])
        self.assertEqual(lost["search"]["status"], "open")
        self.assertFalse(lost["certificates"])
        self.assertTrue(all("residual_flow@1" in row["blockers"] for row in lost["matches"]))

    def test_goal_direction_and_best_checked_bound(self):
        report = discover(S, goal="upper", restrict="X2")
        self.assertEqual(node(report, "restrict_routes")["evidence"]["upper"], (18, 2))
        self.assertEqual(report["best"], "apply/unit_flow")
        self.assertIsNone(node(report, "restrict_routes")["evidence"]["lower"])
        self.assertEqual(node(report, "unit_flow")["evidence"]["upper"], (14, 2))
        self.assertEqual(report["search"]["proposals"]["restrict_routes.model"]["origin"], "agent")

    def test_infeasible_deadline_and_lean(self):
        report = discover(snapshot(TASK, "late"))
        self.assertIn("impossible", report["search"]["result"]["kernel"]["axioms"])
        self.assertTrue(report["search"]["result"]["infeasible"])
        self.assertIsNone(flow(report, "omit_deadlines")["answer"])
        self.assertEqual(flow(report, "omit_deadlines")["lower"], (10, 2))

    def test_replay_rebuilds_with_no_solver(self):
        archive = json.loads(json.dumps(self.new))
        with patch("library.allocation.rewrite.solve", side_effect=AssertionError):
            self.assertEqual(discover(S, opening=OPEN, saved=archive), self.new)
            archive["search"]["result"]["lower"][0] = 14
            with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
                discover(S, opening=OPEN, saved=archive)

    def test_lean_rejects_false_tie_break(self):
        src, names = render(source(S, FEE), (19, 3))
        result, _, _ = check_module(ROOT, src, names)
        self.assertNotEqual(result, "accepted")

    def test_budget_and_profile_are_separate(self):
        report, experiment = compare(S, opening=OPEN, budget=2, limit=3)
        self.assertEqual(experiment["direct"]["status"], "unknown")
        self.assertEqual(report["search"]["status"], "unknown")
        self.assertEqual(report["search"]["spent"], 2)
        self.assertIn("split_activation", report["search"]["frontier"])
        self.assertGreater(experiment["metrics"]["split_activation"]["solve"]["ns"], 0)
        self.assertNotIn("metrics", report)
        self.assertEqual(discover(S, opening=OPEN, budget=2, saved=report), report)

    def test_unavailable_lean_keeps_exact_host_evidence_only(self):
        with patch("formal.allocation.build", side_effect=RuntimeError("offline")):
            archive = discover(S, opening=OPEN)
        self.assertEqual(flow(archive, "split_activation")["lower"], (19, 2))
        self.assertEqual(archive["search"]["status"], "unknown")
        self.assertIsNone(archive["best"])
