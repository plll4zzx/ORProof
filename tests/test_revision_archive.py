"""Same input contract for in-memory and disk compilation. Never extract archive paths."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks import revision_archive as archive
from core.math import Diagnostic, identity
from core.wire import MODULE, REPORT
from frontends import task
from tests.test_revision import ROOT, example


def capture(name):
    d = ROOT/"examples/tasks"
    return archive.snapshot(ROOT, d/(name+".json"), d/(name+"-changes.json"))


def resign(row):
    body = {k:v for k,v in row.items() if k != "id"}
    return dict(body, id=identity(archive.SCHEMA, body))


class RevisionArchive(TestCase):
    def test_both_chains_recompile_without_source_tree_or_path_fallback(self):
        for name in ("schedule", "pack"):
            items = capture(name)
            manifest = example(name)
            original = task.compile_task(ROOT, manifest)
            with patch.object(task, "source", side_effect=AssertionError):
                current = task.compile_task(None, manifest, documents=items["imports"])
                self.assertEqual(current.index(), original.index())
                for change in MODULE.parse(items["changes"], "/changes"):
                    current, original = current.revise(change), original.revise(change)
                    self.assertEqual(current.index(), original.index())
                for key in task.ROLES:
                    files = items["imports"].copy()
                    del files[key]
                    with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
                        task.compile_task(None, manifest, documents=files)
                    files[key] = items["imports"][key]+" "
                    with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                        task.compile_task(None, manifest, documents=files)
                with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                    task.compile_task(ROOT, manifest, documents=items["imports"])
                manifest["imports"]["program"]["path"] = "../original.orp"
                with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                    task.compile_task(None, manifest, documents=items["imports"])

    def test_raw_line_endings_kept_separate_from_module_identity(self):
        items = capture("schedule")
        manifest = example("schedule")
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            for role, ref in manifest["imports"].items():
                path = root/ref["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(items["imports"][role].replace("\r\n", "\n").replace("\n", "\r\n").encode())
            received = archive.snapshot(root, ROOT/"examples/tasks/schedule.json",
                                        ROOT/"examples/tasks/schedule-changes.json")
        self.assertIn("\r\n", received["imports"]["program"])
        self.assertEqual(task.compile_task(None, manifest, documents=received["imports"]).index(),
                         task.compile_task(ROOT, manifest).index())

    def test_compare_complete_records_and_reject_even_reidentified_substitution(self):
        inputs = capture("schedule")
        observed = {"id": "report"}
        def review(root, manifest, changes, report, pin, baseline, *, documents, records):
            self.assertIsNone(root)
            self.assertEqual(documents, inputs["imports"])
            for mode in ("cold", "incremental"):
                records[mode] = [dict(execution={"actions":[i]}, proof={"status":"proved"},
                                      work={"cold":mode == "cold"}, compiled={"revision_ref":i}, order=[[0],[1]])
                                 for i in range(len(changes)+1)]
            return {"report":pin}

        with patch.object(archive.cost_review, "review", review):
            saved = archive.reconstruct(inputs, observed, "report", "base")
            saved = REPORT.parse(REPORT.encode(saved, "/").decode(), "/")
            self.assertEqual(archive.replay(saved, saved["id"], "base"), saved)
            for k in ("order", "proof", "compiled", "execution", "work"):
                corrupt = deepcopy(saved)
                corrupt["revisions"][0].pop(k)
                corrupt = resign(corrupt)
                with self.assertRaisesRegex(ValueError, "reconstructed"):
                    archive.replay(corrupt, corrupt["id"], "base")
            for bad in (dict(acceptance="passed"), dict(publication="allowed"),
                        dict(revisions=saved["revisions"][1:]), dict(trust={})):
                corrupt = resign(dict(saved, **bad))
                with self.assertRaisesRegex(ValueError, "reconstructed"):
                    archive.replay(corrupt, corrupt["id"], "base")
        with patch.object(archive.cost_review, "review", side_effect=AssertionError):
            for pin, base in (("other", "base"), (saved["id"], "other")):
                with self.assertRaisesRegex(ValueError, "identity"):
                    archive.replay(saved, pin, base)

    def test_differing_full_records_cannot_be_coalesced(self):
        def disagree(*args, **kwargs):
            for mode in ("cold", "incremental"):
                kwargs["records"][mode] = [dict(proof="same", execution=mode, work={})]
        with patch.object(archive.cost_review, "review", disagree), self.assertRaisesRegex(ValueError, "different"):
            archive.reconstruct(capture("schedule"), {}, "report", "baseline")
