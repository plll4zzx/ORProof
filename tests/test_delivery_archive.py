"""Preserve synthetic review inputs separately from the proof and archive digests."""
from copy import deepcopy
import json
from unittest import TestCase
from unittest.mock import patch

from checks import delivery_archive as archive
from core.math import Diagnostic, identity
from core.wire import REPORT
from frontends import task
from frontends.delivery_review import SCHEMA, review
from tests.p7.unweighted import PIN as BASELINE
from tests.test_delivery_link import ROOT, TASK, TEXT, BOOK, PIN, SUB


def capture():
    production = ROOT/"examples/production"
    return archive.snapshot(ROOT, ROOT/"examples/tasks/periods-bc.json",
                            ROOT/"docs/legacy/p5/production-case.md", "Table 1-1-1",
                            production/"periods-bc-review.json", production/"periods-bc-submission.json")


def replace_id(row, schema=archive.SCHEMA):
    row["id"] = identity(schema, {k:v for k,v in row.items() if k != "id"})
    return row


class DeliveryArchive(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = capture()
        cls.report = review(ROOT, TASK, TEXT, BOOK, PIN, SUB)
        cls.saved = archive.reconstruct(cls.inputs, cls.report, cls.report["id"], PIN, BASELINE)

    def test_full_cold_replay_without_opening_import_paths(self):
        data = REPORT.parse(REPORT.encode(self.saved, "/archive").decode(), "/archive")
        with patch.object(task, "source", side_effect=AssertionError), \
                patch.object(archive, "snapshot", side_effect=AssertionError):
            actual = archive.replay(data, self.saved["id"], self.report["id"], PIN, BASELINE)
        self.assertEqual(actual, data)
        self.assertEqual(actual["report"]["review"]["authority"], "unverified")
        self.assertEqual(actual["release"], "withheld")
        self.assertEqual(actual["report"]["correspondence"]["result"], "common_witness")

    def test_three_independent_pins_and_current_sources(self):
        pins = [self.saved["id"], self.report["id"], PIN, BASELINE]
        with patch("frontends.delivery_review.execute", side_effect=AssertionError):
            for i in range(4):
                wrong = pins.copy()
                wrong[i] = "0"*64
                with self.subTest(index=i), self.assertRaises(ValueError):
                    archive.replay(self.saved, *wrong)
            with patch.object(archive, "verify", return_value=dict(status="drift")):
                with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                    archive.replay(self.saved, *pins)

    def test_edited_original_or_approval_cannot_borrow_a_valid_report(self):
        with patch("frontends.delivery_review.execute", side_effect=AssertionError):
            for field, substitute in (("document", self.inputs["document"]+" "),
                                      ("caption", "Table 0"), ("reference", "../document.md"),
                                      ("book", json.dumps(dict(BOOK, decisions={}))),
                                      ("submission", json.dumps(dict(SUB, subject="other")))):
                saved = deepcopy(self.saved)
                saved["inputs"][field] = substitute
                replace_id(saved)
                with self.subTest(field=field), self.assertRaises(Diagnostic):
                    archive.replay(saved, saved["id"], self.report["id"], PIN, BASELINE)

    def test_missing_and_mixed_sources_never_fall_back_to_disk(self):
        files = self.inputs["imports"]
        with patch.object(task, "source", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                task.execute(ROOT, TASK, [], documents=files)
            for role in task.ROLES:
                partial = files.copy()
                del partial[role]
                with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
                    task.execute(None, TASK, [], documents=partial)
                partial[role] = files[role]+" "
                with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                    task.execute(None, TASK, [], documents=partial)

    def test_reidentified_proof_is_reconstructed(self):
        saved = deepcopy(self.saved)
        del saved["report"]["run"]["proof"]["original"]["axioms"]["host_originalExit"]
        replace_id(saved["report"], SCHEMA)
        replace_id(saved)
        with self.assertRaisesRegex(Diagnostic, "/proof"):
            archive.replay(saved, saved["id"], saved["report"]["id"], PIN, BASELINE)

    def test_direct_trace_and_withdrawal_use_only_validated_text(self):
        from tests.test_revision import example

        manifest = example("schedule")
        docs = {k:task.source(ROOT, k, v, original=True) for k,v in manifest["imports"].items()}
        saved = task.execute(ROOT, manifest, [])
        saved["proof"] = {}
        with patch.object(task, "source", side_effect=AssertionError), \
                patch("formal.revision.verifier", return_value=lambda *args: {}) as create:
            result = task.execute(None, manifest, [], prove=True, saved=saved, trace=True,
                                  withdrawn=["close@1"], documents=docs)
            self.assertEqual(result, saved)
            self.assertEqual(create.call_args.kwargs["trace_text"], docs["program"].replace("\r\n", "\n"))
