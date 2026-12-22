"""Real kernel checks. Requires the pinned Mathlib bridge, like tests.mathlib_order."""
from unittest import TestCase

from checks.vector_order import packages
from core.analysis.polynomial import propose
from formal import kernel
from formal.polynomial import BRIDGE, generate
from tests.test_polynomial import task
from tests.test_scopes import example, rat


class RealCertificates(TestCase):
    @classmethod
    def setUpClass(cls):
        packages(BRIDGE)
        kernel.lake(kernel.ROOT, "build", "ORProof.Audit").check_returncode()

    def audit(self, scope, candidate, expected):
        code, names, verdict = generate(scope, candidate, propose(scope, candidate))
        status, axioms, log = kernel.audited_module(BRIDGE, code, names)
        self.assertEqual(status, "accepted", log[:1000])
        self.assertEqual(verdict, expected)
        self.assertTrue(kernel.valid_audit(names, axioms))
        return axioms

    def test_real_minimum_and_nonoptimal_stationary_point(self):
        axes = self.audit(*example("quartic"), "refuted")
        self.assertTrue({"refuted", "stationary", "candidateSlope", "bound", "allPieces", "originalOptimum"}
                        <= axes.keys())
        self.assertEqual(sum(name.startswith("piece") for name in axes), 4)

    def test_convexity_and_attainment_on_a_ray(self):
        axes = self.audit(*example("quadratic"), "proved")
        self.assertTrue({"convexity", "candidateOptimal", "optimum", "attained"} <= axes.keys())

    def test_rational_vertex_maximum_singleton_empty_gap_and_left_ray(self):
        for s, x in [
            (task([5, 1, -3], [None, None], "maximize"), rat(1, 6)),
            (task([0, 0, -1], [3, 3], convex=True), 3),
            (task([7], [None, None], convex=True), 7),
            (task([5, 2, 1], [None, -3], convex=True), -3),
            (task([0, rat(-1, 2), rat(3, 2)], [0, 1], convex=True), rat(1, 6)),
        ]:
            with self.subTest(model=s):
                self.assertIn("optimum", self.audit(s, dict(point=x, comparators=[]), "proved"))

    def test_witness_only_when_bound_search_is_inconclusive(self):
        axes = self.audit(task([0, -1], [0, None]), None, None)
        self.assertEqual(set(axes), {"coefficientsAgree", "attained"})

    def test_kernel_refuses_bad_identities_after_bypassing_host_checks(self):
        s, c = example("quartic")
        code, names, _ = generate(s, c, propose(s, c))
        for old, new, rejected in [
            ("(12 : ℝ) *", "(13 : ℝ) *", "piece0"),
            ("HasDerivAt objective (0 : ℝ)", "HasDerivAt objective (1 : ℝ)", "candidateSlope"),
            ("(stitch (-1 : ℝ)", "(stitch (-2 : ℝ)", "allPieces"),
        ]:
            with self.subTest(name=rejected):
                self.assertIn(old, code)
                status, axioms, log = kernel.audited_module(BRIDGE, code.replace(old, new, 1), names)
                self.assertNotEqual(status, "accepted")
                self.assertIn("sorryAx", axioms[rejected], log[:600])
                self.assertNotIn("sorryAx", axioms["attained"], log[:600])

    def test_same_value_at_boundary_does_not_protect_lost_convexity(self):
        s, c = example("quadratic")
        code, names, _ = generate(s, c, propose(s, c))
        old = "def objective (x : ℝ) := (0 : ℝ) + (1 : ℝ) * x^2"
        self.assertIn(old, code)
        bad = code.replace(old, "def objective (x : ℝ) := (2 : ℝ) - x^2")
        status, axioms, log = kernel.audited_module(BRIDGE, bad, names)
        self.assertNotEqual(status, "accepted")
        self.assertIn("sorryAx", axioms["convexity"], log[:600])
        self.assertIn("sorryAx", axioms["coefficientsAgree"], log[:600])
        self.assertIn("sorryAx", axioms["optimum"], log[:600])
        self.assertNotIn("sorryAx", axioms["attained"], log[:600])
