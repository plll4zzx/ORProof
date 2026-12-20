"""The documentation move must preserve criteria, original source pins and rejection paths."""
from copy import deepcopy
import json
from unittest import TestCase

from checks import freeze, trace
from tests.p7 import relocation as moved
from tests.p7.evidence import Mismatch
from tests.p7.unweighted import PIN, ROOT


class DocumentationMigration(TestCase):
    def test_original_baseline_diff_is_just_the_requirement_index(self):
        lock = json.loads((ROOT / freeze.LOCK).read_bytes())
        self.assertEqual(PIN, moved.CURRENT)
        self.assertEqual(freeze._stamp(lock["files"]), moved.CURRENT)
        original = moved.predecessor(lock["files"])
        self.assertEqual(freeze._stamp(original), moved.PREVIOUS)
        self.assertEqual([k for k in original if original[k] != lock["files"][k]], [trace.LOCK])
        inventory, _ = freeze.inventory(ROOT)
        for name, (_, expected) in moved.PAIRS.items():
            self.assertEqual(inventory[name], expected, name)

    def test_only_six_theory_references_moved(self):
        archive = ROOT / "docs/legacy/p7-public"
        old = trace.table((archive / "detailed-design.md").read_text(encoding="utf8"), "snapshot", 3)
        rows = trace.design(ROOT, require_current=True)
        for key, row in rows.items():
            expected = [s.replace("(../../theory/", "(theory/") for s in old[key]]
            self.assertEqual(row["design"], expected, key)
        links = [k for k, row in rows.items() if "(theory/" in row["design"][0]]
        self.assertEqual(links, ["R38", "R39", "R40", "R41", "R43", "R44"])

    def test_replay_rejects_third_digests_and_cross_version_substitution(self):
        name = "tests/p7/unweighted.py"
        old, new = moved.PAIRS[name]
        saved = dict(kind="test", digest=old)
        live = dict(baseline=PIN, additions={name:dict(kind="test", digest=new)})
        moved.check_extension(live, name, saved, moved.PREVIOUS, "/history/")
        with self.assertRaises(Mismatch):
            moved.check_extension(live, name, saved, PIN, "/history/")
        live["additions"][name]["digest"] = "0"*64
        with self.assertRaises(Mismatch):
            moved.check_extension(live, name, saved, moved.PREVIOUS, "/history/")

    def test_facility_replay_binds_all_other_fields(self):
        old, new = moved.PAIRS["tests/p7/facility_pair.py"]
        live = dict(baseline=PIN, sources={"facility_pair.py":new}, budget=31)
        saved = dict(baseline=moved.PREVIOUS, sources={"facility_pair.py":old}, budget=31)
        self.assertEqual(moved.replay_scope(live, saved), saved)
        self.assertEqual(moved.replay_scope(live, deepcopy(live)), live)
        for change in (dict(budget=32), dict(sources={}), dict(baseline="unknown")):
            with self.assertRaises(Mismatch):
                moved.replay_scope(live, dict(saved, **change))
        self.assertEqual(live["baseline"], PIN)
