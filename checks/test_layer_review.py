"""Counterexamples for the M1 layer reviewer. Never run a guarded host here."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from . import layer_review as review
from .acceptance import candidate, decision, migration, replay


class LayerReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checkout = candidate.checkout(migration.CLIENT_FIX)
        cls.root = cls.checkout.__enter__()
        cls.addClassCleanup(cls.checkout.__exit__, None, None, None)
        cls.rows,_ = replay.transcript(candidate.EVIDENCE/"bcee359"/"tasks.zip",migration.CLIENT_FIX)

    def test_review_requires_all_cases_and_controls(self):
        path = candidate.EVIDENCE/"bcee359"/"layers.json"
        data = decision._read(path,"91f5a58b07e668630f7438ee2e803611dc32f171051615a2224c6925642c503b")
        self.assertEqual(data["acceptance"],"open")
        self.assertEqual(data["source"],decision.digest(Path(review.__file__).read_bytes().replace(b"\r\n",b"\n")))
        items = {"D04":dict(status="PENDING")}
        for i,(title,spec) in enumerate(data["criteria"].items(),1):
            key = f"L{i:02}"
            observed = {t:data["results"][key]["observations"][label][1][t]
                        for label in ("positive","negative") for t in spec[label]}
            items[key] = dict(title=title,observed=observed,status="PENDING")
        for row in data["results"].values():
            for key,refs in row["controls"].items():
                items[key] = dict(status="PASSED",artifacts=refs)
        report = dict(items=items,binding=data["binding"],criteria=dict(layers=data["criteria"]))
        self.assertEqual(review.assess(report,data["checks"]),data["results"])
        for key,field in (("L03","negative"),("L09","positive")):
            bad = deepcopy(report)
            test = next(iter(data["results"][key]["observations"][field][1]))
            bad["items"][key]["observed"][test] = "skipped"
            with self.assertRaisesRegex(ValueError,key+"/"+field):
                review.assess(bad,data["checks"])
        items["S10"]["status"] = "PENDING"
        with self.assertRaisesRegex(ValueError,"S10"):
            review.assess(report,data["checks"])

    def test_title_dispatch(self):
        matrix = review.cross_names(self.root,self.rows)
        self.assertEqual(sum(map(len,matrix.values())),30)
        self.assertEqual(len({v for row in matrix.values() for v in row.values()}),6)
        def by_name(root,commands):
            return [(0,self.rows[Path(path).stem+"-index"]) for _,path in commands]
        with patch.object(review.interfaces,"_run",side_effect=by_name):
            with self.assertRaisesRegex(ValueError,"under"):
                review.cross_names(self.root,self.rows)

    def test_component_identity(self):
        self.assertEqual(sorted(review.library(self.root,self.rows)),review.TARGETS["L06"])
        for key in ("revision","theorem"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError,"theorem"):
                rows = deepcopy(self.rows)
                rows["pack"]["proof"]["lemma"][key] = rows["schedule"]["proof"]["lemma"][key]
                review.library(self.root,rows)
        rows = deepcopy(self.rows)
        rows["periods-bc-index"]["library_refs"].pop()
        with self.assertRaisesRegex(ValueError,"component revisions"):
            review.library(self.root,rows)

    def test_wrong_origin_with_same_solution(self):
        self.assertEqual(len(review.trace(self.root,self.rows,"periods-bc","BC")),8)
        for field,value in (("path","/scenarios/1/rows/0"),("scenario","C"),("clause","B/lock")):
            rows = deepcopy(self.rows)
            rows["periods-bc"]["compiled"]["origin_map"]["problem/constraints/0"][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError,"periods-bc"):
                review.trace(self.root,rows,"periods-bc","BC")

    def test_edit_authority_and_open_goals(self):
        _,pending = review.revisions(self.rows)
        self.assertEqual([len(p) for p in pending.values()],[46,61])
        rows = deepcopy(self.rows)
        rows["schedule"]["changes"][0]["edits"][0]["node"] = "value_function"
        with self.assertRaisesRegex(ValueError,"schedule/edit"):
            review.revisions(rows)
        rows = deepcopy(self.rows)
        rows["pack"]["compiled"]["goals"][0]["status"] = "proved"
        with self.assertRaisesRegex(ValueError,"open obligations"):
            review.revisions(rows)

    def test_grade_and_modified_evidence(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"evidence.json"
            pin = review.write(path,{"fixture":True})
            with self.assertRaises(FileExistsError):
                review.write(path,{"fixture":False})
            pairs = {k:[True,True] for k in decision.LEVELS[:4]}
            data = dict(scope="fixture",reason="fixture",controls={},observations=pairs)
            sheet = {"items":{}}
            result = review.ledger(sheet,{"L01":data},path,pin)
            self.assertFalse(sheet["items"])
            item = result["items"]["L01"]
            outcome = decision._check_item(path.parent.resolve(),"L01",dict(kind="layer"),item)
            self.assertEqual(outcome["score"],4)
            pairs["negative"][1] = False
            with self.assertRaisesRegex(ValueError,"disagreement"):
                review.ledger(sheet,{"L01":data},path,pin)
            path.write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError,"different or empty"):
                decision._check_item(path.parent.resolve(),"L01",dict(kind="layer"),item)
