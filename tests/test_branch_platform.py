"""New-target proof checks cannot credit an old archive as an exact local replay."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks import branch_platform as review
from core.math import Diagnostic, identity
from tests.test_branch_bound import RAW, BASE, ACTION, SOLVER, plan


def synthetic_record(report, **edits):
    data = dict(report, **edits)
    del data["id"]
    return dict(data, id=identity("branch-receipt.v1", data))


class CrossPlatform(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.request = plan(dict(ACTION, method="reuse"))
        cls.local = review.branch_bound.certify(RAW, BASE, cls.request)
        version = cls.local["toolchain"]
        other = version.replace(review.VERSION.fullmatch(version)[2], "example-foreign-target")
        cls.fixture = synthetic_record(cls.local, toolchain=other)

    def test_local_strict_replay_and_new_target_are_separate(self):
        source = deepcopy(self.fixture)
        with patch(SOLVER, side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "/replay"):
                review.branch_bound.certify(RAW, BASE, self.request, replay=source)
            with patch.object(review.kernel, "audited_module", wraps=review.kernel.audited_module) as audit:
                actual = review.rederive(RAW, BASE, self.request, source, source["id"])
                audit.assert_called_once()
            self.assertEqual(actual, self.local)
            self.assertNotEqual(actual["id"], source["id"])
            self.assertEqual(actual, review.branch_bound.certify(RAW, BASE, self.request, replay=actual))
        self.assertEqual(source, self.fixture)

    def test_only_target_may_differ_and_parent_must_be_pinned(self):
        version = self.local["toolchain"]
        parts = review.VERSION.fullmatch(version)
        old = self.fixture["toolchain"]
        for value in (version, "unknown", old.replace(parts[1], "0.0.0"),
                      old.replace(parts[3], "000000000000"), old.replace("Release", "Debug")):
            record = synthetic_record(self.fixture, toolchain=value)
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "target"):
                review.expectation(record, record["id"], version)
        for record, pin in ((self.fixture, self.local["id"]), (dict(self.fixture, module="changed"), self.fixture["id"])):
            with self.assertRaisesRegex(ValueError, "identity"):
                review.expectation(record, pin, version)

    def test_even_reidentified_damage_fails_cold_review(self):
        with patch(SOLVER, side_effect=AssertionError):
            for delta in (dict(module="changed"), dict(axioms={}), dict(libraries={}),
                          dict(trust=dict(self.fixture["trust"], release="approved")),
                          dict(tree=dict(self.fixture["tree"], steps=[]))):
                record = synthetic_record(self.fixture, **delta)
                with self.subTest(fields=list(delta)), self.assertRaises(Diagnostic):
                    review.rederive(RAW, BASE, self.request, record, record["id"])
            with patch.object(review.kernel, "audited_module", return_value=("open", {}, "kernel rejected")):
                with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                    review.rederive(RAW, BASE, self.request, self.fixture, self.fixture["id"])

    def test_link_and_local_cannot_be_swapped(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            link = dict(id="link", original=self.fixture["id"], local=self.local["id"])
            def write(a, b):
                (folder/"local.json").write_text(json.dumps(a))
                (folder/"link.json").write_text(json.dumps(b))
            write(self.local, link)
            review.compare(folder, link, self.local, "link")
            for a, b, pin in ((self.fixture, link, "link"), (self.local, dict(link, release=True), "link"),
                              (self.local, link, "other")):
                write(a, b)
                with self.assertRaises(ValueError):
                    review.compare(folder, link, self.local, pin)
