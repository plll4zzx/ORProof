"""Report the first mismatch in the reconstructed task. Never quote a submitted label."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import identity
from core.replay_diff import ReplayMismatch
from frontends import task
from tests.test_revision import ROOT, example


class ReplayLocations(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = example("pack")
        cls.original = task.execute(ROOT, cls.manifest, [])

    def mismatch(self, report):
        with self.assertRaises(ReplayMismatch) as caught:
            task.execute(ROOT, self.manifest, [], saved=report)
        return caught.exception

    def test_direction_constraint_and_goal_follow_only_rebuilt_origins(self):
        for marker in ("direction", "term", "goal"):
            saved = deepcopy(self.original)
            idx = saved["compiled"]
            if marker == "direction":
                idx["direction"] = "minimize"
                expected = dict(module="problem",path="/direction")
            elif marker == "term":
                record = idx["origin_map"]["problem/constraints/0"]
                record["term"] = "other"
                record["path"] = "/constraints/999"
                expected = dict(module="problem",path="/constraints/0")
            else:
                idx["goals"][0]["id"] = "forged"
                idx["goals"][0]["status"] = "proved"
                self.assertEqual(self.mismatch(saved).path,"/compiled/goals/0/status")
                expected = dict(module="program",line=16,column=1)
            with self.subTest(case=marker), patch.object(task, "run", side_effect=AssertionError):
                self.assertEqual(self.mismatch(saved).public["origin"], expected)

    def test_contract_and_projected_clauses_map_to_host_positions(self):
        saved = deepcopy(self.original)
        saved["execution"]["exit"]["goals"][0]["status"] = "changed"
        self.assertEqual(self.mismatch(saved).public["origin"],dict(module="contract",path="/guarantees/0"))
        compiled = task.compile_task(ROOT, example("periods-bc")).index()
        proof = dict(correspondence=dict(clauses=[dict(path="/constraints/0", rule="capacity_first")]))
        other = deepcopy(proof)
        other["correspondence"]["clauses"][0]["path"] = "/constraints/7"
        with self.assertRaises(ReplayMismatch) as caught:
            task.match(proof, other, "/proof", compiled=compiled)
        self.assertEqual(caught.exception.public["origin"],dict(module="problem",path="/scenarios/0/rows/0"))
        self.assertEqual(caught.exception.public["path"], "/proof/correspondence/clauses/0/path")

    def test_first_index_and_strict_json_kinds(self):
        task.match([(1,2)],[[1,2]],"/history")
        for left,right,reason,path in [
                ([1,0],[True,1],"kind","/history/0"),
                ([1],[1,0],"extra","/history/1"),
                ([0,1],[0],"missing","/history/1"),
                ({"a/b~c":1},{}, "missing","/history/a~1b~0c"),
                ({"id":0,"status":"a"},{"status":"b","id":1},"value","/history/status")]:
            with self.subTest(path=path), self.assertRaises(ReplayMismatch) as caught:
                task.match(left,right,"/history")
            self.assertEqual(caught.exception.path,path)
            self.assertEqual(caught.exception.public["reason"],reason)

    def test_untrusted_field_and_dynamic_keys_have_no_public_suffix(self):
        for key in ("private/name~", "123", "direction"):
            saved = deepcopy(self.original)
            saved["execution"][key] = 1
            difference = self.mismatch(saved)
            self.assertEqual(difference.public["path"], "/execution")
            self.assertEqual(difference.public["reason"], "extra")
            with self.assertRaises(ReplayMismatch) as caught:
                task.match(dict(point={key:[1]}),dict(point={key:[0]}),"/execution")
            self.assertEqual(caught.exception.public["path"],"/execution/point")

    def test_pinned_cli_separates_authenticity_from_body_mismatch(self):
        saved = deepcopy(self.original)
        saved["execution"]["trace"][1]["op"] = "protected_name"
        with TemporaryDirectory() as folder:
            file = Path(folder)/"report.json"
            file.write_text(json.dumps(saved))
            for pin, path in ((identity(task.REPORT, self.original),"/report"),
                              (identity(task.REPORT, saved),"/execution/trace/1/op")):
                out = StringIO()
                with redirect_stdout(out):
                    code = task.main(["replay",str(ROOT/"examples/tasks/pack.json"),"--root",str(ROOT),
                                      "--expect",pin,"--report",str(file)])
                self.assertEqual(code,1)
                self.assertNotIn("protected_name",out.getvalue())
                row = json.loads(out.getvalue())["diagnostic"]
                self.assertEqual((row["code"],row["path"],row["redacted"]),("E_EVIDENCE",path,True))
