"""Coverage, domination, independent lower bounds and scope-safe attainment."""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction
import subprocess
from unittest import TestCase
from unittest.mock import patch

from core.analysis import declare_analysis
from core.math import Diagnostic, load
from core.program import explore
from formal.kernel import ROOT, check_module
from library.performance import BRANCHES, _link, generate, verify
from tests.test_move_first import EX, HOST, P, TEXT, compile_program, host


def jobs(*values):
    return P.bind(dict(n=len(values), p=list(values)))


class Performance(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.program = compile_program()
        cls.instance = jobs(2, 2, 2)
        cls.result = verify(cls.program, HOST, cls.instance)
        cls.certificate = cls.result["certificate"]

    def test_kernel_checks_upper_lower_and_attainment(self):
        r = self.result
        self.assertEqual(r["status"], "kernel_tight_checked", r["combination"].get("log"))
        self.assertEqual(r["program_upper"], {"rat": [4, 3]})
        self.assertEqual(r["class_lower"], r["program_upper"])
        self.assertEqual(r["lower_proof"]["scope"], "all_feasible_decisions")
        self.assertEqual(r["lower_proof"]["comparison"]["checked"], 8)
        self.assertEqual(r["worst_case"], dict(status="attained", instance=self.instance.id, actions="all"))
        self.assertEqual(r["tightness"], "proved")
        self.assertEqual(r["upper_proof"]["trust"]["implementation_refinement"], "open")
        self.assertTrue(all(r[k] == "proved" for k in ("coverage", "domination", "zero_reference", "membership")))
        self.assertTrue({"coverageOK", "dominationOK", "pathCoverage", "zeroOK", "transferOK",
                         "checkedPerformance", "Witness.checkedFloor", "classFloor", "tightRatio",
                         "objectiveLink", "worstInput"} <= r["combination"]["axioms"].keys())
        self.assertNotIn("sorryAx", str(r["combination"]["axioms"]))
        self.assertIn("∀ A num den", r["combination"]["appendix"])
        self.assertNotIn("allOutputs", r["lower_proof"]["kernel"]["target_source"])
        self.assertEqual([row["branch"] for row in self.certificate["upper"]["scope"]["paths"]], list(BRANCHES))
        executions = explore(self.program, HOST, self.instance)["executions"]
        self.assertEqual(len(executions), 4)
        self.assertEqual({Fraction(x["exit"]["objective"], 3) for x in executions}, {Fraction(4, 3)})

    def test_missing_paths_origins_and_swapped_scope(self):
        for i in range(len(BRANCHES)):
            bad = deepcopy(self.certificate)
            bad["upper"]["scope"]["paths"].pop(i)
            with self.subTest(branch=i), self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                verify(self.program, HOST, self.instance, bad)
        for name in ("firstOK", "pathCoverage", "dominationOK", "zeroOK", "largeRightBound"):
            bad = deepcopy(self.certificate)
            bad["upper"]["nodes"] = [n for n in bad["upper"]["nodes"] if n["name"] != name]
            with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                verify(self.program, HOST, self.instance, bad)
        for key in ("selector", "algorithm_class", "reference", "computation"):
            bad = deepcopy(self.certificate)
            bad["upper"]["scope"][key] = "changed"
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                verify(self.program, HOST, self.instance, bad)
        other = compile_program(TEXT.replace("prefer machine", "prefer 0"))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            verify(other, HOST, self.instance, self.certificate)
        new = replace(HOST, algorithm_class=replace(HOST.algorithm_class, revision="2"))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            verify(self.program, new, self.instance, self.certificate)

    def test_no_single_execution_or_limit_claim_as_class_floor(self):
        for alternate in (explore(self.program, HOST, self.instance)["executions"][0],
                          dict(self.certificate["lower"], attainment="limit"),
                          dict(self.certificate["lower"], lower={"rat": [5, 3]}), None):
            with self.assertRaises(Diagnostic):
                verify(self.program, HOST, self.instance, dict(self.certificate, lower=alternate))
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            verify(self.program, HOST, jobs(1, 1, 2), self.certificate)
        for task in (host(actions="fixed"), host(guarantees=[dict(kind="ratio", amount=2, reference="optimum")]),
                     declare_analysis(HOST.contract, load(EX / "analysis/online.json")),
                     replace(HOST, algorithm_class=replace(HOST.algorithm_class, membership="deterministic_total"))):
            with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
                generate(self.program, task)

    def test_false_lower_or_upper_keeps_independent_results(self):
        r = verify(self.program, HOST, jobs(1, 1, 2))
        self.assertEqual(r["status"], "kernel_bounds_checked", r["combination"].get("log"))
        self.assertEqual(r["class_lower"], {"rat": [1, 1]})
        self.assertEqual(r["tightness"], "open")
        self.assertNotIn("tightRatio", r["combination"]["declarations"])
        self.assertEqual(r["worst_case"]["status"], "open")
        wrong = compile_program(TEXT.replace("load[machine] == best", "best <= load[machine]"))
        incomplete = verify(wrong, HOST, self.instance)
        self.assertEqual(incomplete["class_lower"], self.result["class_lower"])
        self.assertIsNone(incomplete["program_upper"])
        self.assertIn("choicesOK", incomplete["upper_proof"]["diagnostic_goals"])
        self.assertEqual(incomplete["tightness"], "open")

    def test_zero_cost_does_not_count_as_attainment(self):
        for instance in (jobs(), jobs(0, 0, 0)):
            with self.subTest(instance=instance.id):
                r = verify(self.program, HOST, instance)
                self.assertEqual(r["status"], "kernel_bounds_checked", r["combination"].get("log"))
                self.assertEqual(r["class_lower"], {"rat": [1, 1]})
                self.assertEqual(r["zero_reference"], "proved")
                self.assertEqual(r["worst_case"]["status"], "open")
                self.assertNotIn("worstInput", r["combination"]["declarations"])

    def test_kernel_refuses_missing_case_and_wrong_dominance(self):
        graph, source = generate(self.program, HOST)
        names = [n["name"] for n in graph["nodes"]]
        for old, new, theorem in (
                (".empty, .zero, .first", ".empty, .first", "pathCoverage"),
                ("- 4 * (x.B : Int)", "- 5 * (x.B : Int)", "dominationOK")):
            self.assertIn(old, source)
            status, _, log = check_module(ROOT, source.replace(old, new), names)
            self.assertNotEqual(status, "accepted", log)
            self.assertIn("ORPROOF_AXIOMS " + theorem, log)
            self.assertIn("sorryAx", log.split("ORPROOF_AXIOMS " + theorem, 1)[1].splitlines()[0])

    def test_budget_and_failed_combination_do_not_close_tightness(self):
        short = verify(self.program, HOST, self.instance, self.certificate, limit=4)
        self.assertEqual(short["lower_proof"]["status"], "unknown")
        self.assertEqual(short["program_upper"], self.result["program_upper"])
        self.assertIsNone(short["class_lower"])
        self.assertEqual(short["tightness"], "open")
        with patch("library.performance.check_module", side_effect=subprocess.TimeoutExpired("lean", 1)):
            pending = _link(HOST, self.instance, self.result["upper_proof"], self.result["lower_proof"],
                            self.certificate["composition"])
            self.assertEqual(pending["status"], "unknown")
