"""The optional Mathlib review must bind the task, dependencies and external identity."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks import vector_order as review
from tests.test_revision import ROOT, example


class VectorOrder(TestCase):
    def test_expectation_from_original_task(self):
        for name, order, optimum, ref, ok in (("schedule", "IsLeast", 2, 2, True),
                                             ("pack", "IsGreatest", 15, 15, True),
                                             ("schedule-longest", "IsLeast", 2, 1, False)):
            manifest = example(name)
            current = review.compile_task(ROOT, manifest)
            execution = review.run(current.revision.program, current.analysis, current.instance)
            with patch.object(review.revision, "render", side_effect=AssertionError):
                appendix, claim = review.expected(ROOT, manifest, current, execution)
            self.assertEqual((claim["order"], claim["optimum"], claim["benchmark"], claim["contract_met"]),
                             (order, optimum, ref, ok))
            self.assertIn("reviewExit : Exit reviewed", appendix)
            self.assertIn(f"reviewOrder : {order} (values reviewed) ({optimum})", appendix)
            self.assertIn("reviewDomain", appendix)
            report = review.audit_domains(current)
            self.assertEqual(claim["domain_report"], report["digest"])
            self.assertEqual((claim["decisions"], claim["sites"]), (report["decisions"], len(report["goals"])))
            self.assertIn("reviewAllDomains", appendix)
            self.assertIn("reviewSites", appendix)
            self.assertEqual(claim["binding"], "named_fold_resolution")
            for name in ("reviewBinding", "reviewMeaning", "reviewBenchmark"):
                self.assertIn("theorem "+name, appendix)
                self.assertIn(name, review.THEOREMS)

    def test_invalid_domain_metadata(self):
        current = review.compile_task(ROOT, example("schedule"))
        report = review.audit_domains(current)
        row = report["goals"][0]
        for change in (dict(reached=True), dict(reached=-1), dict(module="problem"), dict(empty="other"),
                       dict(rule="index"), dict(rule="unchecked")):
            with self.assertRaises(ValueError):
                review.literal_sites(dict(report, goals=[dict(row, **change)]))

    def test_lock_checked_before_loading_packages(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("lake-manifest.json", "lakefile.toml"):
                (root/name).write_bytes((review.BRIDGE/name).read_bytes())
            with patch.object(review, "checkout") as check:
                pins = review.packages(root)
                self.assertEqual(check.call_count, 9)
                self.assertEqual(pins["mathlib"], "c44e0c8ee63ca166450922a373c7409c5d26b00b")
                for name in ("lake-manifest.json", "lakefile.toml"):
                    check.reset_mock()
                    path = root/name
                    old = path.read_bytes()
                    path.write_bytes(old+b" ")
                    with self.assertRaisesRegex(ValueError, "dependency lock"):
                        review.packages(root)
                    check.assert_not_called()
                    path.write_bytes(old)

    def test_import_coverage_and_receipt(self):
        with TemporaryDirectory() as tmp:
            roots = {name: Path(tmp).resolve()/name for name in ("lean", "mathlib", "ORProofF0")}
            lines = ["ORPROOF_COUNT 7"]
            for name, owner in (("Init.Prelude", "lean"), ("ORProof.VectorTask", "ORProofF0"),
                                ("ORProof.Expected", "ORProofF0"),
                                ("ORProof.Reachability", "ORProofF0"),
                                ("ORProof.Named", "ORProofF0"),
                                ("Mathlib.Order.Bounds.Basic", "mathlib"),
                                ("Mathlib.Data.Int.Order.Basic", "mathlib")):
                path = roots[owner]/(name.replace(".", "/")+".olean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(name.encode())
                lines.append(f"ORPROOF_IMPORT {name} {path}")
            def read(rows):
                return review.imported("\n".join(rows), roots)
            modules = read(lines)
            omissions = [["ORPROOF_COUNT 6", *lines[1:i], *lines[i+1:]] for i in range(1,len(lines))]
            for rows in (lines[:-1], lines[1:], lines+lines[-1:], *omissions,
                         [*lines[:-1], lines[-1].replace("Int.Order", "Nat.Order")]):
                with self.assertRaises(ValueError):
                    read(rows)
            path.write_bytes(b"replacement")
            self.assertNotEqual(modules, read(lines))
            actual = dict(id="a", modules=modules, ok=True)
            review.match(actual, actual, "a")
            for saved, pin in ((actual, "b"), (dict(actual, ok=1), "a"),
                               (dict(actual, modules=read(lines)), "a")):
                with self.assertRaises(ValueError):
                    review.match(actual, saved, pin)

    def test_review_retains_host_statements_and_producer_digest(self):
        for name in ("schedule", "pack", "schedule-longest"):
            manifest = example(name)
            code, names, subject = review.prepare(ROOT, manifest, [])
            current = review.compile_task(ROOT, manifest)
            run = review.run(current.revision.program, current.analysis, current.instance)
            module, _, _ = review.revision.decision_module(current, run)
            self.assertEqual(subject["producer"], review.kernel.digest(module))
            self.assertIn(module, code)
            statements = subject["host_claims"]["statements"]
            self.assertIn("sourceExit", statements)
            self.assertEqual({"host_"+n for n in statements}, {n for n in names if n.startswith("host_")})
