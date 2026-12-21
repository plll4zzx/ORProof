"""A synthetic host review is separate from the solver, task and purchase authorization."""
from contextlib import redirect_stdout
from copy import deepcopy
from dataclasses import replace
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.intent import REVIEW, inventory
from core.math import Diagnostic, identity, load
from frontends.intent_review import evaluate, main, sources
from library.allocation.data import snapshot
from library.allocation.model import original

ROOT = Path(__file__).resolve().parents[1]
TASK = ROOT/"examples/production/task.json"
DOC = ROOT/"docs/legacy/p5/production-case.md"
BOOK = ROOT/"examples/production/late-review.json"
TABLE = "Table 1-1-1"
EXPECTED = "428612537ebd00ba24d0142a2b5eab83f2f971321a7e5cf764d1d4ec7376fb1a"


class Intent(TestCase):
    def setUp(self):
        self.spec = load(TASK)
        self.sources = sources(DOC, TABLE)
        self.book = load(BOOK)

    def run_review(self, **kwargs):
        return evaluate(self.spec, "late", self.sources, self.book, EXPECTED, **kwargs)

    def test_deadline_is_missing_and_violated(self):
        report = self.run_review()
        scope = report["inventory"]
        self.assertEqual(len(scope["terms"]), 37)
        self.assertEqual(scope["fields"]["deadlines"], ["BR03"])
        for rule, row in scope["rules"].items():
            for term in row["terms"]:
                self.assertIn(rule, scope["terms"][term])
        for name, form in report["formulations"].items():
            self.assertEqual(form["missing_hard"], ["BR03"] if name == "no_deadline" else [])
            for dest, rules in form["rows"].items():
                for key in rules:
                    self.assertIn(dest, form["links"][key]["rows"])
        w = report["witness"]
        self.assertEqual(w["failed_rules"], ["BR03"])
        self.assertEqual(scope["terms"][w["failed_terms"][0]], ["BR03"])
        self.assertEqual(report["pending"], ["BR05"])
        self.assertTrue(report["purchase_pending"])
        self.assertEqual(report["release"], "withheld")
        self.assertEqual(report["authority"], "unverified")
        # Independent order/bucket check, without relying on the term-to-rule links.
        x = w["point"]["x"]
        n = len(self.spec["buckets"])
        late = [(i, j) for i, deadline in enumerate(self.spec["deadlines"])
                for j, shift in enumerate(self.spec["shifts"]) if shift > deadline and x[i*n+j]]
        self.assertEqual(late, [(0, 3)])
        self.assertEqual(x[3], 1)
        for i, demand in enumerate(self.spec["demand"]):
            self.assertEqual(sum(x[i*n:(i+1)*n]), demand)
        for j, cap in enumerate(self.spec["scenarios"]["late"]["capacity"]):
            self.assertLessEqual(sum(x[j::n]), cap)

    def test_different_snapshot_rule_owner_or_source_never_reuses_review(self):
        with patch("library.allocation.model.solve", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                evaluate(self.spec, "base", self.sources, self.book, EXPECTED)
            for key, value in (("revision", "2"), ("owner", "other"), ("priority", 2),
                               ("interpretation", "a different deadline"), ("approval", "confirmed")):
                spec = deepcopy(self.spec)
                spec["rules"]["BR03"][key] = value
                with self.subTest(key=key), self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                    evaluate(spec, "late", self.sources, self.book, EXPECTED)
            self.sources["BR03"]["statement"] += " revised"
            with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                self.run_review()

    def test_missing_sources_swapped_terms_and_wrong_book(self):
        root = original(snapshot(self.spec, "late"))
        left, right, *tail = root.clauses
        swapped = replace(root, clauses=(replace(left, original_terms=right.original_terms),
                                         replace(right, original_terms=left.original_terms), *tail))
        self.assertNotEqual(inventory(swapped, self.sources)["id"], self.book["subject"])
        bad = deepcopy(self.book)
        bad["decisions"]["BR03"]["owner"] = "wrong"
        for pin, code in ((EXPECTED, "E_EVIDENCE"), (identity(REVIEW, bad), "E_AUTHORITY")):
            with self.assertRaisesRegex(Diagnostic, code):
                evaluate(self.spec, "late", self.sources, bad, pin)
        del self.sources["BR03"]
        with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
            self.run_review()

    def test_unconfirmed_rule_cannot_be_cleared_by_simulation(self):
        self.spec["rules"]["BR03"]["approval"] = "unconfirmed"
        request = evaluate(self.spec, "late", self.sources)
        self.book["subject"] = request["id"]
        self.book["decisions"]["BR03"]["clause"] = request["rules"]["BR03"]["id"]
        report = evaluate(self.spec, "late", self.sources, self.book, identity(REVIEW, self.book))
        self.assertEqual(report["pending"], ["BR03", "BR05"])
        self.book["decisions"]["BR05"]["status"] = "declined"
        report = evaluate(self.spec, "late", self.sources, self.book, identity(REVIEW, self.book))
        self.assertEqual((report["pending"], report["declined"]), (["BR03"], ["BR05"]))
        self.assertEqual(report["release"], "withheld")
        self.book["purpose"] = "release"
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            evaluate(self.spec, "late", self.sources, self.book, identity(REVIEW, self.book))

    def test_no_violation_does_not_restore_missing_hard_rule(self):
        request = evaluate(self.spec, "base", self.sources)
        self.book["subject"] = request["id"]
        report = evaluate(self.spec, "base", self.sources, self.book, identity(REVIEW, self.book))
        self.assertTrue(report["witness"]["original_feasible"])
        self.assertEqual(report["witness"]["failed_rules"], [])
        self.assertEqual(report["formulations"]["no_deadline"]["missing_hard"], ["BR03"])

    def test_unreviewed_real_data_wrong_doc_or_missing_decision(self):
        for path, table in ((TASK, TABLE), (DOC, "Unknown")):
            with self.assertRaises(Diagnostic):
                sources(path, table)
        self.spec["provenance"]["kind"] = "observed"
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            self.run_review()
        self.spec = load(TASK)
        del self.book["decisions"]["BR05"]
        with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
            evaluate(self.spec, "late", self.sources, self.book, identity(REVIEW, self.book))

    def test_cli_cold_witness_verification_without_search(self):
        def cli(*args, code=0):
            out = StringIO()
            with redirect_stdout(out):
                self.assertEqual(main([str(TASK), "--case", "late", "--document", str(DOC),
                                       "--caption", TABLE, *args]), code)
            return json.loads(out.getvalue())
        args = ["--review", str(BOOK), "--expect-review", EXPECTED]
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"report.json"
            self.assertEqual(cli("--inventory")["subject"], self.book["subject"])
            fresh = cli(*args, "--output", str(path))
            with patch("library.allocation.model.solve", side_effect=AssertionError):
                replay = [*args, "--replay", str(path), "--expect", fresh["id"]]
                self.assertEqual(cli(*replay), fresh)
                saved = load(path)
                saved["witness"]["failed_terms"] = []
                path.write_text(json.dumps(saved))
                self.assertEqual(cli(*replay, code=1)["code"], "E_EVIDENCE")
