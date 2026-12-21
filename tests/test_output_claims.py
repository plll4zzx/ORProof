"""A valid proof for a different schedule or network cannot authorize this return."""
from copy import deepcopy
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from formal import delivery, kernel, repair
from frontends.task import compile_task, execute
from library.flow import Arc, Network
from library.flow_priority import assess
from tests.test_backend_gate import FAULTS, simulated

ROOT = Path(__file__).resolve().parents[1]


class OutputClaims(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.Delivery", "ORProof.Repair",
                    "ORProof.Expected").check_returncode()
        task = load(ROOT/"examples/tasks/periods-bc.json")
        row = execute(ROOT, task, [])["execution"]
        cls.args = compile_task(ROOT, task).projection, row["output"]["point"], row["projection"]["decision"]

    def test_schedule_cannot_change_the_origin_of_the_return(self):
        src, names = delivery.generate(*self.args)
        wrong = src.replace("theorem originalExit : ∃ a, Common originalData",
                            "def another := originalData\ntheorem originalExit : ∃ a, Common another")
        self.assertNotEqual(wrong, src)
        self.assertEqual(kernel.audited_module(kernel.ROOT, wrong, names)[0], "accepted")
        with patch.object(delivery, "generate", return_value=(wrong,names)):
            with self.assertRaisesRegex(Diagnostic, "ORPROOF_STATEMENT originalExit"):
                delivery.certify(*self.args)

    def test_incomplete_audit_cannot_prove_original_return(self):
        for fault in FAULTS:
            def backend(root, source, names):
                self.assertIn("host_originalDomain", names)
                self.assertIn("host_originalExit", names)
                return simulated(names, fault)

            with self.subTest(fault=fault), patch.object(kernel, "build"), patch.object(kernel, "lake") as lake, \
                    patch.object(kernel, "check_module", side_effect=backend) as run:
                lake.return_value.returncode = 0
                with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                    delivery.certify(*self.args)
                run.assert_called_once()

    def test_equal_cost_cannot_replace_the_proved_flow(self):
        network = Network((1, -1), (Arc(0,1,0,1,1),)*2)
        report = assess(network, [1,1])
        other = deepcopy(report)
        other["evidence"]["flow"].reverse()
        self.assertNotEqual(report, other)
        self.assertEqual(assess(network, [1,1], evidence=other["evidence"]), other)
        code, names = repair.render(network, [1,1], other)
        self.assertEqual(kernel.audited_module(kernel.ROOT, code, names)[0], "accepted")
        with patch.object(repair, "render", return_value=(code, names)):
            with self.assertRaisesRegex(Diagnostic, "E_PROOF"):
                repair.check(network, [1,1], report)

    def test_cut_with_the_same_deficit_cannot_replace_the_network(self):
        def route(cost):
            return Network((3,-3), (Arc(0,1,1,2,cost),))

        network, other = route(1), route(2)
        report, substitute = (assess(n, [1]) for n in (network, other))
        self.assertEqual(report["result"], substitute["result"])
        code, names = repair.render(other, [1], substitute)
        self.assertEqual(kernel.audited_module(kernel.ROOT, code, names)[0], "accepted")
        with patch.object(repair, "render", return_value=(code,names)):
            with self.assertRaisesRegex(Diagnostic, "E_PROOF"):
                repair.check(network, [1], report)

    def test_repair_cannot_reoptimize_or_change_the_assessment(self):
        network = Network((2,-2), (Arc(0,1,1,2,1),))
        report = assess(network, [1])
        forged = deepcopy(report)
        forged["result"]["status"] = "infeasible"
        with patch("library.flow_priority.solve", side_effect=AssertionError):
            actual = repair.check(network, [1], report)
            self.assertIn("host_minimumPlan", actual["axioms"])
            self.assertIn("host_scores", actual["axioms"])
            for row in (forged, dict(report, weight=True), dict(report, network="other"),
                        dict(report, evidence=None)):
                with self.assertRaises(Diagnostic):
                    repair.check(network, [1], row)
