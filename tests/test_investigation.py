"""P5-07. Separate proposal, executable counterexample, envelope and class proof."""
from copy import deepcopy
import json
from unittest import TestCase
from unittest.mock import patch

from core.knowledge import Catalog
from core.math import Diagnostic, identity, load
from core.synthesis.methods import combine
from library.allocation.data import snapshot
from library.allocation.prefix import prefix_bound, prefix_problem
from library.investigation import EX, METHODS, host, investigate

HOST = host()
PATCH = load(EX/"synthesis/scan.patch.json")


class Investigation(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prefix = investigate(HOST, PATCH, budget=7)

    def test_replay_projection_without_search(self):
        saved = json.loads(json.dumps(self.prefix, sort_keys=True))
        with patch("core.analysis.projection._partition", side_effect=AssertionError), \
                patch("core.synthesis.methods._solve", side_effect=AssertionError):
            result = investigate(HOST, PATCH, saved=saved, budget=7)
        self.assertEqual(identity("archive", result), identity("archive", self.prefix))
        self.assertEqual(result["pending"], ["kernel"])
        self.assertIsNone(result["selected"])
        seed, scan, left, right, final, child, methods = result["events"]
        for row in (seed, scan):
            self.assertEqual(row["trial"]["status"], "refuted")
            self.assertEqual(row["trial"]["witness"]["exit"]["objective"], 3)
        self.assertEqual(scan["revision"]["parent"], seed["revision"]["id"])
        self.assertEqual([r["status"] for r in scan["attempts"]],
                         ["unsupported", "invalid", "parameterizable"])
        self.assertEqual(scan["attempts"][0]["trial"]["status"], "refuted")
        self.assertEqual(scan["attempts"][1]["diagnostic"]["code"], "E_UNBOUND")
        self.assertEqual(child["revision"]["parent"], scan["revision"]["id"])
        for row, name in ((left, "largeLeft"), (right, "largeRight")):
            self.assertEqual(row["revision"], scan["revision"]["id"])
            self.assertEqual(row["restore"]["branch"], name)
            self.assertIn("firstOK", row["restore"]["row"]["origin"]["goals"])
            self.assertEqual(row["projection"]["result"]["minimum"], {"rat": [3, 2]})
            self.assertIsNone(row["class_lower"])
        self.assertEqual(final["derivation"]["projection"]["result"]["parameter"], {"rat": [2, 3]})
        self.assertEqual(child["trial"]["family"], "open")
        self.assertEqual([r["origin"] for r in child["controls"]], ["manual", "fixed_template"])
        self.assertEqual(child["controls"][1]["program"], child["revision"]["program"])
        self.assertEqual(len(methods["runs"]), 6)

    def test_composed_tightness_uses_projected_rows(self):
        result = investigate(HOST, PATCH)
        self.assertEqual(result["status"], "kernel_tight_checked")
        kernel = result["events"][-1]
        self.assertEqual(kernel["envelope"]["status"], "kernel_envelope_checked")
        proof = kernel["proof"]
        self.assertEqual(proof["program_upper"], {"rat": [4, 3]})
        self.assertEqual(proof["class_lower"], proof["program_upper"])
        self.assertEqual(proof["lower_proof"]["comparison"]["checked"], 8)
        self.assertIn("tightRatio", proof["combination"]["axioms"])
        self.assertEqual(result["selected"], kernel["revision"])
        bounds = result["events"][4]["derivation"]["bounds"]
        self.assertEqual(proof["certificate"]["upper"]["scope"]["linear_bounds"],
                         identity("linear-bounds", bounds))

    def test_template_cannot_claim_class(self):
        forged = deepcopy(self.prefix)
        forged.update(selected=forged["events"][5]["revision"]["id"],
                      status="kernel_tight_checked", pending=[])
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            investigate(HOST, PATCH, budget=7, saved=forged)
        with patch("library.investigation.verify_envelope", return_value={"status": "kernel_envelope_checked"}), \
                patch("library.performance.verify", return_value={"status": "kernel_bounds_checked"}):
            open_result = investigate(HOST, PATCH)
        self.assertEqual(open_result["pending"], ["tightness"])
        self.assertIsNone(open_result["selected"])

    def test_scope_before_simulation(self):
        optimum = host(contract=EX/"analysis/optimum.json")
        online = host(analysis=EX/"analysis/online.json")
        with patch("library.investigation.screen", side_effect=AssertionError):
            for task in (optimum, online):
                with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                    investigate(task, PATCH, budget=7, saved=self.prefix)
                with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                    investigate(task, dict(PATCH, task=task.id))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            investigate(HOST, dict(PATCH, task=optimum.id))

    def test_tampered_method_and_counterexample(self):
        forged = deepcopy(self.prefix)
        forged["events"][-1]["runs"]["small"]["proposal"]["multipliers"]["work"] = -1
        with self.assertRaisesRegex(Diagnostic, "E_SIGN"):
            investigate(HOST, PATCH, budget=7, saved=forged)
        forged = deepcopy(self.prefix)
        forged["events"][0]["trial"]["witness"]["exit"]["objective"] = 2
        with self.assertRaises(Diagnostic):
            investigate(HOST, PATCH, budget=7, saved=forged)

    def test_ablation_keeps_failed_attempts_and_projection_fallback(self):
        coarse = investigate(HOST, PATCH, refine=False)
        self.assertEqual(coarse["pending"], ["refine"])
        self.assertEqual(coarse["spent"], 3)
        self.assertFalse(coarse["events"][-1]["projection"]["result"]["fits"])
        self.assertIsNone(coarse["selected"])
        with patch("library.investigation.combine", side_effect=AssertionError):
            direct = investigate(HOST, PATCH, budget=7, retrieve=False)
        self.assertEqual(direct["events"][:-1], self.prefix["events"][:-1])
        self.assertEqual(direct["pending"], ["kernel"])
        self.assertEqual(direct["events"][-1]["origin"], "projection_only")

    def test_budget_is_a_prefix(self):
        for n in range(7):
            row = investigate(HOST, PATCH, budget=n)
            self.assertEqual(row["events"], self.prefix["events"][:n])
            self.assertEqual(row["status"], "open")
            self.assertTrue(row["pending"])
        for n in (-1, True):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                investigate(HOST, PATCH, budget=n)

    def test_incomplete_structure_does_not_refute_family(self):
        partial = dict(PATCH, edits=PATCH["edits"][:1])
        result = investigate(HOST, partial)
        self.assertEqual(result["reason"], "unsupported_structure")
        self.assertEqual(result["pending"], ["edit"])
        self.assertIsNone(result["selected"])
        self.assertEqual(result["events"][1]["attempts"][0]["trial"]["family"], "open")

    def test_existing_threshold_credits_proof_only(self):
        proposal = deepcopy(PATCH)
        guard = proposal["edits"][0]["body"][-1][-1][0][1]
        guard[1][1], guard[2][1] = 2, 3
        events = investigate(HOST, proposal, budget=6)["events"]
        self.assertEqual(events[-1]["change"], "proof")
        self.assertEqual(events[-1]["revision"], events[1]["revision"])

    def test_method_rebinds_to_allocation(self):
        s = snapshot(load(EX/"production/task.json"), "repair2")
        branch, scope = prefix_problem(s)
        run = combine(Catalog(load(METHODS)), s.id, scope, scope, branch, ["due", "total"])
        small = self.prefix["events"][-1]["runs"]["small"]
        self.assertEqual(run["binding"]["revision"], small["binding"]["revision"])
        self.assertNotEqual(run["equations"], small["equations"])
        self.assertEqual(run["outcome"], "proposed")
        bound = prefix_bound(s, run["proposal"])
        self.assertEqual(bound["combination"]["weights"], [4, 2])
        self.assertEqual((bound["fixed"], bound["lower"]), (6, 14))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            prefix_bound(s, small["proposal"])

    def test_method_blockers_and_authority(self):
        s = snapshot(load(EX/"production/task.json"), "repair2")
        branch, scope = prefix_problem(s)
        spec = load(METHODS)
        args = (s.id, scope, scope, branch)
        row = combine(Catalog(spec), *args, ["due", "total"], unavailable=["due"])
        self.assertEqual(row["missing"], ["due"])
        self.assertIsNone(row["proposal"])
        self.assertEqual(row["binding"]["status"], "missing_premises")
        self.assertEqual(combine(Catalog(spec), *args, ["total"])["outcome"], "open")
        spec["entries"][0]["theorem_ref"] = "automatic_success"
        with self.assertRaisesRegex(Diagnostic, "E_METHOD"):
            Catalog(spec)
