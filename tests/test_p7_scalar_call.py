"""Compare integer problem observations, with separate proofs for each execution path."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.math import load
from orproof.driver import ROOT, study


class ScalarCall(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        ex = ROOT/"examples"
        self.standard = (ex/"step_capacity.json",ex/"contracts/family_optimal.json",
                         ex/"analysis/increments.json")
        self.scalar = ex/"p7/construction/ScalarPack.orp"
        self.model = ex/"p7/construction/ObjectPack.orp"

    def run_scalar(self,key,data,action="run",source=None):
        return study(None,source or self.scalar.read_text(),self.out/key,entry=self.scalar,
                     action=action,standard=(*self.standard,[data]),limit=100)

    def input_file(self,n):
        path = self.out/f"{n}.json"
        path.write_bytes(('{"capacity":%d}' % n).encode())
        return path

    def test_contract_and_bad_return(self):
        data = self.input_file(4)
        r = self.run_scalar("proof",data,"prove")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(r["backend"],"composition")
        self.assertEqual(r["correspondence"]["reference_execution"],"proved")
        self.assertEqual(r["correspondence"]["runtime_refinement"],"open")
        src = self.scalar.read_text().replace("return current + 1","return current + 2")
        bad = self.run_scalar("wrong",data,"prove",src)
        self.assertEqual(bad["status"],"open")
        self.assertEqual(bad["issue"]["stage"],"family")
        self.assertIn("familyBound",load(self.out/"wrong/feedback.json")["blocked"])

    def test_same_decision(self):
        for n,expected in [(0,0),(4,2),(5,2),(14,7),(20,7)]:
            with self.subTest(capacity=n):
                data = self.input_file(n)
                digest = sha256(data.read_bytes()).hexdigest()
                key = f"scalar{n}"
                scalar = self.run_scalar(key,data)
                self.assertEqual(scalar["status"],"executed",scalar.get("issue"))
                self.assertEqual(load(self.out/key/"ir.json")["model"][-1],digest)
                self.assertEqual(scalar["versions"]["before"]["exit"]["conclusion"],"optimal")
                model = study(None,self.model.read_text(),self.out/f"model{n}",entry=self.model,
                              action="evaluate",data_path=data)
                self.assertEqual(model["status"],"executed",model.get("issue"))
                self.assertEqual(model["input"],digest)
                self.assertEqual(model["state_correspondence"],["increase"])
                self.assertEqual(model["output"],dict(x=expected))
                self.assertEqual(scalar["output"],dict(kind="solution",point=model["output"]))
                for report in (model,scalar):
                    self.assertEqual(report["exit_status"],"execution_checked")
                    self.assertEqual(report["family"],"open")

    def test_exact_fit_rejected_by_strict_guard(self):
        src = self.model.read_text().replace("+ 1) <= c,increase","+ 1) < c,increase")
        bad = study(None,src,self.out/"strict",entry=self.model,action="evaluate",
                    data_path=self.input_file(4))
        self.assertEqual(bad["status"],"open")
        self.assertEqual(bad["issue"].get("lemma"),"optimal",bad["issue"])
        self.assertNotIn("output",bad)
