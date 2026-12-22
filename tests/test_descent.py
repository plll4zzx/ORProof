"""Family contract, trace equality and negative checks for bounded descent."""
from unittest import TestCase

from core.math import Diagnostic
from formal import kernel, reversal
from library.two_opt import MOVES, improve, tour_problem
from tests.test_two_opt import START, TOUR, host


class DescentTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT, "build", "ORProof.Descent")
        if built.returncode:
            raise AssertionError(built.stdout[-600:])
        cls.d = list(dict(TOUR.parameters)["d"])

    def test_boundary_does_not_upgrade_a_partial_scan(self):
        for b in (0, 4, 5, 10, 14, 15, 16, 190):
            with self.subTest(budget=b):
                r = improve(TOUR, host(), START, budget=b)
                proof = r["kernel"]
                self.assertEqual(proof["status"], "kernel_checked", proof.get("log", "")[-900:])
                self.assertTrue({"selectedRun", "finalScan", "exitContract", "ORProof.Reversal.contract",
                                 "ORProof.Descent.Plan.exhausted"} <= proof["axioms"].keys())
                p = proof["policy"]
                self.assertEqual((p["width"], p["sufficient"], p["budget"], p["evaluated"]), (5, 190, b, min(b, 15)))
                self.assertEqual(p["implementation_refinement"], "open")
                self.assertEqual(p["closed"], b >= 15)
                self.assertEqual("localOK" in proof["axioms"], b >= 15)
                self.assertEqual("output" in r, b >= 15)
                self.assertEqual(r["costs"], [37, 35, 34][:1 + b // 5])
                self.assertEqual(r["global_optimality"], "open")

    def test_empty_neighborhood_closes_without_work(self):
        for n in (1, 3):
            x = tour_problem(n).bind(dict(d=[0] * (n * n)))
            r = improve(x, host(x), dict(t=list(range(n))), budget=0)
            self.assertEqual(r["status"], "local_checked", r["kernel"].get("log", "")[-900:])
            self.assertEqual(r["kernel"]["policy"]["sufficient"], 0)
            self.assertEqual(r["evaluated"], 0)

    def check_failure(self, source, names, broken, intact):
        status, axioms, log = kernel.check_module(kernel.ROOT, source, names)
        self.assertNotEqual(status, "accepted")
        for name in broken:
            self.assertIn("sorryAx", axioms[name], log[-900:])
        for name in intact:
            self.assertNotIn("sorryAx", axioms[name], log[-900:])

    def test_feasible_improvement_is_not_enough_to_prove_the_selected_action(self):
        # The first move costs 35. A later tied move also costs 35 and a worse
        # improving move costs 36. All three satisfy the old single-step check.
        for a, price in [([2, 4], 35), ([3, 4], 36)]:
            with self.subTest(action=a):
                point = MOVES.apply(START, a)
                src, names = reversal.render(self.d, [START["t"], point["t"]], [a], [37, price], False, False,
                                             budget=5, evaluated=5, last_scan=[])
                self.check_failure(src, names, ["selectedRun", "exitContract"], ["step1", "nonworse", "scanCharge"])

    def test_false_prefix_and_lower_charge_are_independently_detected(self):
        point = MOVES.apply(START, [1, 2])
        src, names = reversal.render(self.d, [START["t"], point["t"]], [[1, 2]], [37, 35], False, False,
                                     budget=7, evaluated=6, last_scan=[[1, 3], [1, 2]])
        self.check_failure(src, names, ["finalScan", "scanCharge", "exitContract"], ["step1", "selectedRun"])

    def test_same_local_point_cannot_close_one_evaluation_early(self):
        step = MOVES.apply(START, [1, 2])
        final = MOVES.apply(step, [3, 4])
        actions = [[1, 2], [3, 4]]
        scan = [list(pair) for pair in MOVES.actions(5)]
        src, names = reversal.render(self.d, [START["t"], step["t"], final["t"]], actions, [37, 35, 34],
                                     False, True, budget=14, evaluated=15, last_scan=scan)
        self.check_failure(src, names, ["selectedRun", "exitContract"], ["localOK", "step2", "scanCharge"])

    def test_partial_or_untyped_budget_is_rejected(self):
        for params in [dict(evaluated=0), dict(budget=0), dict(budget=False, evaluated=0, last_scan=[]),
                       dict(budget=1, evaluated=1, last_scan=[[True, 2]])]:
            with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                reversal.render(self.d, [START["t"]], [], [37], False, False, **params)
