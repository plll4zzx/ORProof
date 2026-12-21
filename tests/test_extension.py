"""Exercise the program loader in a disposable checkout with a separate source pin."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks import extension, freeze
from checks.trace import ROOT
from core.math import Diagnostic, load
from tests.cover_oracle import covers


BASE = "examples/p7/cover/"
MATCH = dict(model=BASE+"model.json", analysis=BASE+"offline.json", data=BASE+"path.json",
             program=BASE+"matching.orp", contract=BASE+"twice.json")
EXACT = dict(MATCH, program=BASE+"exact.orp", contract="examples/contracts/family_optimal.json")


class Extension(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in freeze.REQUIRED | {EXACT["contract"]}:
            self.add(name)
        self.baseline = freeze.snapshot(self.root)
        (self.root/freeze.LOCK).write_text(json.dumps(self.baseline))
        for name in set(MATCH.values()) | {EXACT["program"]}:
            self.add(name)
        replace = patch.object(extension, "ROOT", self.root)
        replace.start()
        self.addCleanup(replace.stop)
        self.options = dict(baseline=self.baseline["id"])

    def add(self, name, data=None):
        path = self.root/name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes((ROOT/name).read_bytes() if data is None else data)

    def test_two_programs_against_independent_oracle(self):
        data = load(self.root/MATCH["data"])
        valid = set(covers(data["n"], list(zip(data["left"], data["right"]))))
        optimum = min(bin(point).count("1") for point in valid)
        for paths, factor in ((EXACT, 1), (MATCH, 2)):
            pin = extension.review(paths, **self.options)["id"]
            result = extension.execute(paths, expect=pin, **self.options)
            self.assertEqual(result["status"], "execution_checked")
            self.assertEqual(result["execution"]["family"], "open")
            exit_ = result["execution"]["exit"]
            point = sum(value << i for i, value in enumerate(exit_["point"]["x"]))
            self.assertIn(point, valid)
            self.assertEqual(bin(point).count("1"), exit_["objective"])
            self.assertLessEqual(exit_["objective"], factor*optimum)
            saved = json.loads(json.dumps(result))
            extension.execute(paths, expect=pin, saved=saved, **self.options)
            for key in ("program", "task", "approval", "status", "instance", "execution"):
                changed = deepcopy(saved)
                changed[key] = None
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    extension.execute(paths, expect=pin, saved=changed, **self.options)

    @patch("checks.extension.parse", side_effect=AssertionError)
    @patch("checks.extension.declare", side_effect=AssertionError)
    def test_every_dependency_checked_before_decoding(self, declare, parse):
        policy = extension.review(MATCH, **self.options)
        for node in policy["scope"]["sources"].values():
            name = node["path"]
            self.add(name, b"not parseable")
            with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
                extension.execute(MATCH, expect=policy["id"], **self.options)
            self.add(name)
            with self.assertRaisesRegex(Diagnostic, "E_WITHDRAWN"):
                extension.execute(MATCH, expect=policy["id"], withdrawn=[node["sha256"]], **self.options)
        for withdrawn in ([policy["id"]], [self.baseline["id"]], ["bad"],
                          [policy["scope"]["inventory"]], [policy["scope"]["interpreter"]]):
            with self.assertRaisesRegex(Diagnostic, "E_WITHDRAWN"):
                extension.execute(MATCH, expect=policy["id"], withdrawn=withdrawn, **self.options)
        for opts in (dict(limit=100), dict(fuel=10)):
            with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
                extension.execute(MATCH, expect=policy["id"], **opts, **self.options)
        with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
            extension.execute(EXACT, expect=policy["id"], **self.options)
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            extension.review(MATCH, limit=True, **self.options)

    def test_replay_rechecks_current_withdrawals_and_inventory(self):
        pin = extension.review(MATCH, **self.options)["id"]
        saved = extension.execute(MATCH, expect=pin, **self.options)
        model = saved["approval"]["scope"]["sources"]["model"]["sha256"]
        with patch.object(extension, "run", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "E_WITHDRAWN"):
                extension.execute(MATCH, expect=pin, saved=saved, withdrawn=[model], **self.options)
            self.add("library/p7/extra.lean", b"unregistered")
            with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
                extension.execute(MATCH, expect=pin, saved=saved, **self.options)
            self.add("library/p7/extra.py", b"unregistered")
            with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                extension.review(MATCH, **self.options)

    def test_canonical_paths_lock_and_line_endings(self):
        for path in (".", "/abs.orp", BASE+"../cover/exact.orp", BASE+"/exact.orp",
                     BASE+"missing.orp", "library/p7/Matching.lean", "core/program/runtime.py"):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                extension.review(dict(MATCH, program=path), **self.options)
        with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
            extension.review(MATCH, baseline="0"*64)
        name = MATCH["program"]
        body = (self.root/name).read_bytes().replace(b"\r\n", b"\n")
        self.add(name, body)
        pin = extension.review(MATCH, **self.options)["id"]
        self.add(name, body.replace(b"\n", b"\r\n"))
        with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
            extension.execute(MATCH, expect=pin, **self.options)
        self.add("formal/kernel.py", b"changed")
        with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
            extension.review(MATCH, **self.options)

    def test_program_bytes_are_not_reopened_after_admission(self):
        pin = extension.review(EXACT, **self.options)["id"]
        decode = extension.loads

        def replacing_decode(text):
            self.add(EXACT["program"], b"program v2")
            return decode(text)

        with patch.object(extension, "loads", side_effect=replacing_decode):
            result = extension.execute(EXACT, expect=pin, **self.options)
        self.assertEqual(result["status"], "execution_checked")
        with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
            extension.execute(EXACT, expect=pin, **self.options)
