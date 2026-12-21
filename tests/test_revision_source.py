"""Joining two proof paths must preserve each measured revision, even with identical modules."""
from copy import deepcopy
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json
from unittest import TestCase
from unittest.mock import patch

from checks import revision_source as link, vector_order as order
from core.math import Diagnostic, identity
from core.wire import MODULE
from frontends import task
from tests.test_revision_archive import ROOT, capture, resign


def fixture(name):
    inputs = capture(name)
    manifest = MODULE.parse(inputs["task"], "/task")
    changes = MODULE.parse(inputs["changes"], "/changes")
    current = task.compile_task(ROOT, manifest)
    rows, cases = [], []
    verify = order.revision.verifier(include_local=False)
    for i, edit in enumerate([None, *changes]):
        if i:
            current = current.revise(edit)
        execution = order.run(current.revision.program, current.analysis, current.instance)
        proof = verify(current, execution)
        rows.append(dict(compiled=current.index(), proof=proof, execution=execution,
                         order=[None]*proof["checked_points"]))
        _, _, case = order.prepare(ROOT, manifest, changes[:i])
        # Only stand in for the extra Mathlib declarations in this unit test.
        cases.append(dict(case, axioms={**proof["axioms"], **{k:[] for k in order.THEOREMS}}))
    env = dict(baseline="base", lean=proof["toolchain"], sources={
        "ORProof."+k:dict(package="ORProofF0",source=v) for k,v in proof["source_check"]["libraries"].items()})
    saved = resign(dict(schema=link.revision_archive.SCHEMA, inputs=inputs, revisions=rows,
                        baseline="base", measurement={"id":"measured"}))
    return saved, dict(schema=link.source_order.SCHEMA, environment=env, status="kernel_checked", cases=cases)


def check(saved, built):
    source = dict(built, id=identity(link.source_order.SCHEMA, built))
    with patch.object(link.revision_archive, "replay", return_value=saved), \
            patch.object(link.source_order, "audit", return_value=source) as audit:
        result = link.review([(saved, saved["id"])], "base")
        cases = audit.call_args.args[0]
        assert audit.call_args.kwargs == {"embedded": True}
        assert [len(changes) for _,changes,_ in cases] == list(range(len(saved["revisions"])))
        return result


class RevisionSource(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pack = fixture("pack")
        cls.failed = fixture("schedule-longest")

    def test_archived_text_reconstructs_same_module_with_no_path_fallback(self):
        inputs = capture("schedule")
        manifest = json.loads(inputs["task"])
        changes = json.loads(inputs["changes"])
        expected = order.prepare(ROOT, manifest, changes)
        files = {k:v.replace("\r\n","\n").replace("\n","\r\n") for k,v in inputs["imports"].items()}
        with patch.object(task,"source", side_effect=AssertionError), patch.object(order,"source",side_effect=AssertionError):
            self.assertEqual(order.prepare(None,manifest,changes,documents=files), expected)
            for key in files:
                with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                    order.prepare(None,manifest,changes,documents=dict(files, **{key:files[key]+" "}))

    def test_both_counterexamples_remain_in_denominator(self):
        saved, built = self.failed
        report = check(saved, built)
        self.assertEqual([r["verdict"] for r in report["links"]], ["refuted","refuted"])
        self.assertEqual(report["acceptance"],"open")
        self.assertEqual(report["local_lemmas"],"archive_replay_only")
        other = deepcopy(built)
        other["cases"][0]["decision"]["contract_met"] = True
        with self.assertRaisesRegex(ValueError, "verdict"):
            check(saved, other)

    def test_identical_producer_cannot_hide_missing_or_swapped_revision(self):
        saved, built = self.pack
        a,b = built["cases"]
        self.assertEqual(a["producer"],b["producer"])
        report = check(saved,built)
        self.assertNotEqual(*[r["domains"] for r in report["links"]])
        for cases in ([a], [b,a], [a,a], [a,b,b]):
            with self.assertRaises(ValueError):
                check(saved,dict(built,cases=cases))
        for field in ("changes","revision","producer","reference","host_claims","inputs"):
            other = deepcopy(built)
            other["cases"][0][field] = "wrong"
            with self.assertRaises(ValueError):
                check(saved,other)
        for field in ("point","direction","decisions","objective","optimum","benchmark","domain_report","order"):
            other = deepcopy(built)
            other["cases"][0]["decision"][field] = False
            with self.assertRaises(ValueError):
                check(saved,other)

    def test_axioms_and_library_sources_have_to_match(self):
        saved,built = self.pack
        for field in ("source","lean","axioms","missing","extra"):
            other = deepcopy(built)
            audit = other["cases"][1]["axioms"]
            if field == "source":
                other["environment"]["sources"]["ORProof.Expected"]["source"] = "other"
            elif field == "lean":
                other["environment"]["lean"] += "x"
            elif field == "axioms":
                audit["host_sourceExit"] = []
            elif field == "missing":
                del audit["reviewOrder"]
            else:
                audit["extra"] = []
            with self.assertRaises(ValueError):
                check(saved,other)

    def test_all_pins_and_counts_checked_before_starting_proofs(self):
        saved, _ = self.failed
        pair = (saved,saved["id"])
        short = resign(dict(saved,revisions=saved["revisions"][:1]))
        with patch.object(link.revision_archive,"replay",side_effect=AssertionError):
            for pairs in ([], [pair, pair], [pair]*9, [pair,(self.pack[0],"wrong")], [(short,short["id"])]):
                with self.assertRaises(ValueError):
                    link.review(pairs,"base")
            with self.assertRaises(ValueError):
                link.review([pair],"other")

    def test_replay_pins_outer_report_and_rejects_edited_link_after_rehash(self):
        saved, built = self.failed
        result = check(saved, built)
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()), patch.object(link,"review",return_value=result) as run:
            src, dst = Path(tmp)/"archive.json", Path(tmp)/"report.json"
            src.write_text(json.dumps(saved))
            args = ["--archive",str(src),saved["id"],"--baseline","base"]
            self.assertEqual(link.main(args+["--output",str(dst)]),0)
            self.assertEqual(link.main(args+["--output",str(dst)]),1)
            replay = args+["--replay",str(dst),"--expect"]
            self.assertEqual(link.main(replay+[result["id"]]),0)
            run.reset_mock()
            self.assertEqual(link.main(replay+["other"]),1)
            run.assert_not_called()
            altered = json.loads(dst.read_bytes())
            altered["links"].pop()
            del altered["id"]
            altered["id"] = identity(link.SCHEMA, altered)
            dst.write_text(json.dumps(altered))
            self.assertEqual(link.main(replay+[altered["id"]]),1)
            run.assert_called_once()
