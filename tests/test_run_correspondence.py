"""Check new and old observations without changing the strict historical replayer."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from checks import jsp_platform as platform
from checks.run_correspondence import compare_trace, runtime
from core.math import identity
from tests.p7 import jsp_replay as jsp
from tests.p7.evidence import Mismatch, read_report


class Correspondence(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary, cls.pin = read_report(jsp.RECEIPTS/"jsp-report.json")
        cls.version = cls.primary["host"]["python"]
        cls.sources = jsp.archive_sources(jsp.interpreter())
        cls.runtimes = runtime(cls.version, cls.sources, jsp.ARCHIVE_RUNTIME)
        cls.program = jsp.PROGRAMS["cyclic"]
        instance = jsp.MODEL.bind(jsp.jobs.read_fixture(jsp.MANIFEST["instances"][0]))
        cls.trace = jsp.run(cls.program, jsp.TASK, instance, fuel=jsp.BUDGET, limit=1)
        cls.old = cls.primary["jobs"][0]["primary"]["cyclic"]["trace"]

    def test_pinned_observation_preserves_original_identity(self):
        before = deepcopy(self.trace)
        pair = compare_trace(self.program, jsp.TASK, self.trace, self.runtimes, self.old)
        self.assertEqual(pair["local"], identity("execution", self.trace))
        self.assertNotEqual(pair["local"], pair["original"])
        self.assertNotEqual(pair["local_binding"], pair["original_binding"])
        self.assertEqual(self.trace, before)
        self.assertNotIn("implementation", pair)
        if jsp.interpreter()["version"] != self.version:
            with self.assertRaisesRegex(Mismatch, "/runtime"):
                jsp.archive_trace(self.program, self.trace)

    def test_same_cost_changed_actions_and_decision(self):
        for edit in (lambda r: r["actions"].pop(), lambda r: r["output"]["point"]["x"].reverse(),
                     lambda r: r["counts"].update(reads=0), lambda r: r.update(selector="changed"),
                     lambda r: r["implementation"].update(runtime=jsp.ARCHIVE_RUNTIME)):
            changed = deepcopy(self.trace)
            edit(changed)
            self.assertEqual(changed["exit"]["objective"], self.trace["exit"]["objective"])
            with self.assertRaises(ValueError):
                compare_trace(self.program, jsp.TASK, changed, self.runtimes, self.old)
        with self.assertRaisesRegex(ValueError, "foreign execution"):
            compare_trace(jsp.PROGRAMS["earliest"], jsp.TASK, self.trace, self.runtimes, self.old)

    def test_reject_changed_sources_and_toolchain(self):
        for version, sources in ((self.version+" ", self.sources), (self.version, dict(self.sources, extra="0"))):
            with self.assertRaisesRegex(ValueError, "runtime"):
                runtime(version, sources, jsp.ARCHIVE_RUNTIME)
        toolchain = self.primary["b03"]["controls"][0]["proof"]["toolchain"]
        other = toolchain.replace("x86_64-w64-windows-gnu", "arm64-apple-darwin23.6.0")
        self.assertEqual(platform.versions(toolchain, other)["local"], other)
        for changed in (other.replace("4.19.0", "4.19.1"), other.replace("6caaee", "1caaee"), other+" "):
            with self.assertRaisesRegex(Mismatch, "release or commit"):
                platform.versions(toolchain, changed)

    def test_reject_original_receipt_or_source_swap_before_reconstruction(self):
        repair_pin = read_report(jsp.RECEIPTS/"jsp-repair.json")[1]
        with patch.object(jsp, "reconstruct", side_effect=AssertionError):
            for pins in ((repair_pin, self.pin), (self.pin, repair_pin)):
                with self.assertRaisesRegex(Mismatch, "/receipts|/source"):
                    platform.derive(*pins, jsp.PIN, "0"*64)

    def test_transfer_correspondence_recomputes_full_body(self):
        local = dict(b03=jsp.transfer.b03())
        links = platform.controls(self.primary, deepcopy(local), self.runtimes)
        self.assertEqual(set(links[0]["executions"]), {"round_run", "dual_run"})
        forged = deepcopy(self.primary)
        forged["b03"]["controls"][0]["transfer"]["dual_run"]["counts"]["reads"] = -1
        with self.assertRaisesRegex(ValueError, "different execution evidence"):
            platform.controls(forged, local, self.runtimes)
