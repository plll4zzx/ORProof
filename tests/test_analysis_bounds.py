"""P4-07. A host supplies rows, a proposal supplies weights, a trace supplies reality."""
from copy import deepcopy
from fractions import Fraction
from unittest import TestCase
from unittest.mock import patch

from core.analysis.linear import Row
from core.math import Diagnostic, load
from formal.kernel import ROOT, check_module
from formal.relaxation import verify as verify_bound
from frontends.bounds import verify
from library.allocation.data import snapshot
from library.allocation.model import original
from library.allocation.prefix import prefix_bound
from library.concretize import concretize, inspect_point, replay_witness
from library.performance import analysis_model, generate
from library.schedule_model import Model
from tests.test_move_first import EX, HOST, P, TEXT, compile_program, host

PROGRAM = compile_program()
MUTANT = compile_program(TEXT.replace("2 * bound", "3 * bound"))
SMALL = load(EX / "analysis/small.json")
SUSPECT = load(EX / "analysis/suspect.json")
MODEL = analysis_model(PROGRAM, HOST)
CERT = MODEL.propose()


class Bounds(TestCase):
    def test_independent_linear_transfer_for_all_paths(self):
        with patch.object(Model, "propose", side_effect=AssertionError("proposal replay")):
            r = verify(PROGRAM, HOST, CERT)
        self.assertEqual(r["status"], "kernel_transfer_checked", r["kernel"].get("log"))
        self.assertEqual(r["program_upper"], {"rat": [4, 3]})
        self.assertEqual(r["tightness"], "open")
        self.assertEqual(r["branches"]["small"]["scale"], 2)
        self.assertEqual(r["branches"]["small"]["weights"], [0, 0, 0, 3, 3, 3, 1])
        self.assertEqual(set(r["branches"]), {"empty", "zero", "first", "small", "largeLeft", "largeRight"})
        names = r["kernel"]["axioms"]
        self.assertTrue({"pathCoverage", "coverageOK", "dominationOK", "zeroOK", "smallBound",
                         "transferOK", "checkedPerformance"} <= set(names))
        self.assertNotIn("sorryAx", str(names))
        self.assertEqual(r["kernel"]["graph"]["scope"]["analysis_model"], MODEL.id)
        goals = {g["kind"]: g for g in r["goals"]}
        self.assertEqual(goals["quality"]["theorem"], "transferOK")
        self.assertEqual(goals["budget"]["status"], "static_checked")
        self.assertEqual(goals["termination"]["status"], "proved")
        nodes = {n["name"]: n for n in r["kernel"]["graph"]["nodes"]}
        self.assertIn("workOK", nodes["smallBound"]["dependencies"])

    def test_lean_cannot_bypass_the_combination(self):
        graph, source = generate(PROGRAM, HOST, linear=CERT)
        pre, small = source.split("theorem smallBound", 1)
        wrong = small.replace("= 2 * (-abstractGap x)", "= 3 * (-abstractGap x)", 1)
        self.assertNotEqual(small, wrong)
        status, _, log = check_module(ROOT, pre+"theorem smallBound"+wrong, [n["name"] for n in graph["nodes"]])
        self.assertNotEqual(status, "accepted")
        self.assertRegex(log, r"ORPROOF_AXIOMS smallBound .*sorryAx")

    def test_reject_untrusted_rows_broken_weights_or_missing_path(self):
        for kind, code in (("missing", "E_MISSING"), ("negative", "E_SIGN"), ("dropped", "E_COMBINATION"),
                           ("origin", "E_ROW"), ("row", "E_ROW"), ("target", "E_ROW"), ("branch", "E_ROW")):
            saved = deepcopy(CERT)
            item = saved["bounds"]["small"]
            if kind == "missing":
                del saved["bounds"]["empty"]
            elif kind in ("negative", "dropped"):
                item["multipliers"]["small"] = -1 if kind == "negative" else 0
            elif kind == "origin":
                item["branch"]["rows"][3]["origin"]["origins"] = []
            elif kind == "row":
                item["branch"]["rows"][3]["constant"] = 100
            elif kind == "target":
                item["branch"]["goal"]["terms"]["z"] = 3
            else:
                item["branch"]["branch"] = "largeLeft"
            with self.subTest(kind=kind), self.assertRaisesRegex(Diagnostic, code):
                verify(PROGRAM, HOST, saved)

    def test_changed_source_threshold_basis_and_rule(self):
        g = load(EX / "analysis/b01.json")["guarantees"][0]
        changed = host(guarantees=[dict(g, bound=1)])
        for p, task in ((PROGRAM, changed), (MUTANT, HOST)):
            alternate = analysis_model(p, task)
            self.assertNotEqual(MODEL.id, alternate.id)
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                alternate.check(CERT)
        self.assertEqual(analysis_model(MUTANT, HOST).subject["threshold"], {"rat": [1, 1]})
        with self.assertRaisesRegex(Diagnostic, "E_COMBINATION"):
            verify(MUTANT, HOST)
        with patch("formal.loops.build", side_effect=RuntimeError("offline")):
            failed = verify(PROGRAM, HOST, CERT)
        self.assertEqual(failed["transfer"], "open")
        self.assertIsNone(failed["program_upper"])

    def test_valid_refinement_requires_parent_and_has_new_identity(self):
        facts = dict(left=1, right=1, work=1)
        row = Row.make("pair", dict(base=2, q=1, z=-2), 0, dict(rule="add"))
        revised = MODEL.refine("small", row, facts)
        self.assertNotEqual(revised.id, MODEL.id)
        self.assertEqual(revised.subject["analysis"], MODEL.subject["analysis"])
        self.assertEqual(revised.branches[-1], MODEL.branches[-1])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            revised.check(CERT)
        saved = revised.propose()
        saved["bounds"]["small"]["multipliers"].update(left=0, right=0, work=0, pair={"rat": [3, 2]})
        result = verify(PROGRAM, HOST, saved)
        self.assertEqual(result["status"], "kernel_transfer_checked", result["kernel"].get("log"))
        saved["refinements"][0]["multipliers"]["work"] = 0
        with self.assertRaisesRegex(Diagnostic, "E_COMBINATION"):
            verify(PROGRAM, HOST, saved)
        with self.assertRaisesRegex(Diagnostic, "E_COMBINATION"):
            MODEL.refine("small", Row.make("fake", dict(base=2, q=1, z=-2), -1, dict(rule="add")), facts)
        with self.assertRaisesRegex(Diagnostic, "E_ORIGIN"):
            Row.make("missing", dict(base=1), 0, {})

    def test_constant_and_fractional_coefficients(self):
        from core.analysis.linear import Branch
        src = Row.make("a", dict(x=Fraction(1, 3)), Fraction(-1, 2), dict(rule="test"))
        goal = Row.make("b", dict(x=Fraction(1, 6)), Fraction(-1, 4), dict(rule="test"))
        branch = Branch("fractional", ("x",), (src,), goal)
        proof = branch.propose("model", dict(a=Fraction(1, 2)))
        got = branch.check("model", proof)
        self.assertEqual((got["scale"], got["rows"], got["weights"]), (12, [6], [1]))

    def test_abstract_violation_kept_until_actual_replay(self):
        candidate = inspect_point(analysis_model(MUTANT, HOST), SUSPECT)
        self.assertEqual(candidate["abstract_gap"], {"rat": [1, 3]})
        self.assertFalse(candidate["counterexample"])
        with self.assertRaisesRegex(Diagnostic, "E_REGION"):
            inspect_point(MODEL, SUSPECT)
        other = P.bind(dict(n=3, p=[2, 2, 2]))
        for opts in (dict(instance=other), dict(fuel=1), dict(limit=2)):
            attempted = concretize(MUTANT, HOST, SUSPECT, **opts)
            self.assertEqual(attempted["status"], "needs_concretization")
            self.assertFalse(attempted["counterexample"])
        result = concretize(MUTANT, HOST, SUSPECT)
        self.assertTrue(result["counterexample"])
        saved = result["certificate"]
        self.assertEqual(saved["execution"]["actions"], [0, 1, 0])
        self.assertEqual(saved["inputs"]["p"], [1, 1, 2])
        self.assertEqual(saved["violation"], {"rat": [1, 3]})
        self.assertEqual(result["family"], "open")
        with patch("library.concretize.explore", side_effect=AssertionError("search")):
            self.assertEqual(result, replay_witness(MUTANT, HOST, saved))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay_witness(PROGRAM, HOST, saved)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay_witness(MUTANT, HOST, saved, instance=other)
        saved["occurrence"]["job"] = 0
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            replay_witness(MUTANT, HOST, saved)

    def test_equality_empty_and_zero_witnesses(self):
        empty = dict(branch="empty", base=0, a=0, b=0, q=0, z=0)
        for point in (SMALL, empty, dict(empty, branch="zero"), dict(empty, branch="first", base=2, q=2, z=2)):
            r = concretize(PROGRAM, HOST, point)
            self.assertEqual(r["status"], "realized")
            self.assertFalse(r["counterexample"])
            self.assertEqual(replay_witness(PROGRAM, HOST, r["certificate"]), r)

    def test_production_cost_uses_its_own_rows_and_offset(self):
        spec = load(EX / "production/task.json")
        s = snapshot(spec, "repair2")
        report = prefix_bound(s)
        self.assertEqual((report["fixed"], report["lower"]), (6, 14))
        self.assertEqual(report["combination"]["weights"], [4, 2])
        self.assertEqual(report["release"], "withheld")
        with patch("core.analysis.linear.Branch.propose", side_effect=AssertionError("generator")):
            self.assertEqual(prefix_bound(s, report["certificate"]), report)
        proof = verify_bound(original(s).instance, report["step"])
        self.assertEqual(proof["status"], "kernel_bound_checked", proof.get("log"))
        self.assertEqual(proof["transfer"]["bound"], 14)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            prefix_bound(snapshot(spec, "repair1"), report["certificate"])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            prefix_bound(s, CERT["bounds"]["small"])
        report["certificate"]["multipliers"]["due"] = 3
        with self.assertRaisesRegex(Diagnostic, "E_COMBINATION"):
            prefix_bound(s, report["certificate"])
