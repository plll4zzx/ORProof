"""A successful lookup or cached module cannot revive a withdrawn exit theorem."""
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.knowledge import Catalog
from core.math import Diagnostic, load
from formal import kernel, revision
from frontends import task
from tests.test_revision import ROOT, example


class LemmaWithdrawal(TestCase):
    def setUp(self):
        self.manifest = example("schedule")
        self.spec = load(ROOT/self.manifest["imports"]["library"]["path"])
        self.current = task.compile_task(ROOT, self.manifest)
        self.execution = task.execute(ROOT, self.manifest, [])["execution"]

    def test_active_cached_and_cold_paths(self):
        prove = revision.verifier()
        initial = prove(self.current, self.execution)
        self.assertEqual(initial["lemma"]["entry"], "ratio_of_lower@1")
        blocked = replace(self.current, catalog=Catalog(self.spec, withdrawn=["ratio_of_lower@1"]))
        with patch.object(kernel, "build", side_effect=AssertionError):
            for verifier in (prove, revision.verifier(cold=True)):
                with self.assertRaisesRegex(Diagnostic, "E_WITHDRAWN"):
                    verifier(blocked, self.execution)
        unrelated = replace(self.current, catalog=Catalog(self.spec, withdrawn=["close@1"]))
        self.assertEqual(prove(unrelated, self.execution), initial)

    def test_forged_source_sort_or_in_memory_library_revision(self):
        for change in ("source", "sort", "entry"):
            spec = load(ROOT/self.manifest["imports"]["library"]["path"])
            row = next(r for r in spec["entries"] if r["id"] == "ratio_of_lower")
            if change == "source":
                row["source"] = "foreign.lean"
            elif change == "sort":
                spec["predicates"]["lower_bound"] = ["Unrelated"]
                spec["predicates"]["minimum_ratio"] = ["Unrelated"]
                spec["predicates"]["local_ratio"] = ["Unrelated"]
                spec["predicates"]["upper_bound"] = ["Unrelated"]
                spec["predicates"]["maximum_ratio"] = ["Unrelated"]
                for r in spec["entries"]:
                    if r["id"].startswith("ratio_of_"):
                        r["binders"]["$g"] = "Unrelated"
            else:
                row["examples"].append("later")
            catalog = Catalog(spec)
            refs = tuple((k,e.revision) for k,e in sorted(catalog.entries.items()))
            current = replace(self.current, catalog=catalog,
                              library_refs=self.current.library_refs if change == "entry" else refs)
            with self.subTest(change=change), self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                revision.render(current, self.execution)

    def test_refutation_survives_unrelated_lemma_withdrawal(self):
        m = example("schedule-longest")
        saved = task.execute(ROOT, m, [], prove=True)
        self.assertEqual(saved["proof"]["status"], "refuted")
        self.assertIsNone(saved["proof"]["lemma"])
        checked = task.execute(ROOT, m, [], saved=saved, prove=True, withdrawn=["ratio_of_lower@1"])
        self.assertEqual(checked, saved)

    def test_replay_requires_pinned_proved_report_and_exact_version(self):
        with TemporaryDirectory() as tmp:
            file = Path(tmp)/"receipt.json"
            def cli(action, *options):
                output = StringIO()
                with redirect_stdout(output):
                    code = task.main([action, str(ROOT/"examples/tasks/schedule.json"), "--root", str(ROOT),
                                      "--report", str(file), *options])
                return code, json.loads(output.getvalue())
            self.assertEqual(cli("run", "--withdraw", "close@1")[0], 1)
            self.assertFalse(file.exists())
            code, new = cli("run", "--prove")
            self.assertEqual(code, 0)
            original = file.read_bytes()
            pin = ("--expect", new["digest"])
            for invalid, expected in ((("close@9",), "E_ENTRY"), (("close@1","close@1"), "E_SCOPE"),
                                      (("ratio_of_lower@1",), "E_WITHDRAWN")):
                options = [arg for ref in invalid for arg in ("--withdraw", ref)]
                code, reply = cli("replay", *pin, *options)
                self.assertEqual((code, reply["diagnostic"]["code"]), (1, expected))
            code, replay = cli("replay", *pin, "--withdraw", "close@1")
            self.assertEqual((code, replay["digest"]), (0, new["digest"]))
            self.assertEqual(replay["withdrawal_check"]["withdrawn"], ["close@1"])
            self.assertNotEqual(replay["withdrawal_check"]["id"], new["digest"])
            self.assertEqual(file.read_bytes(), original)
            trial = task.execute(ROOT, self.manifest, [])
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                task.execute(ROOT, self.manifest, [], saved=trial, prove=True, withdrawn=["close@1"])
