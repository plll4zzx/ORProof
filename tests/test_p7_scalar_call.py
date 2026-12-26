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
                direct = study(None,self.model.read_text(),self.out/f"direct{n}",entry=self.model,
                               action="evaluate",data_path=data)
                self.assertEqual(direct["status"],"executed",direct.get("issue"))
                self.assertEqual(direct["input"],digest)
                self.assertEqual(direct["state_correspondence"],["increase"])
                self.assertEqual(direct["output"],dict(x=expected))
                entry = self.model.with_name("PackSteps.orp")
                model = study(None,entry.read_text(),self.out/f"model{n}",entry=entry,
                              action="evaluate",data_path=data)
                self.assertEqual(model["status"],"executed",model.get("issue"))
                self.assertEqual(model["input"],digest)
                self.assertEqual(model["state_correspondence"],["increase"])
                events = load(self.out/key/"before.json")["trace"]
                calls = [e["value"] for e in events if e["op"]=="return" and e["procedure"]=="Increase"]
                writes = [e["assignments"][0][2] for e in events if e["op"]=="update"]
                self.assertEqual([e["taken"] for e in events if e["op"]=="while"],[True]*expected+[False])
                self.assertEqual(calls,writes)
                self.assertEqual(writes,list(range(1,expected+1)))
                self.assertEqual(model["output"],dict(x=expected,changes=writes))
                self.assertEqual(scalar["output"],dict(kind="solution",point=dict(x=model["output"]["x"])))
                for report in (direct,model,scalar):
                    self.assertEqual(report["exit_status"],"execution_checked")
                    self.assertEqual(report["family"],"open")

    def test_old_value_log_fails_even_with_same_result(self):
        entry = self.model.with_name("PackSteps.orp")
        source = entry.read_text().replace("cons(quantity(increase(current(s))),nil())",
                                           "cons(quantity(current(s)),nil())")
        bad = study(None,source,self.out/"old",entry=entry,action="evaluate",data_path=self.input_file(4))
        self.assertEqual(bad["status"],"open")
        self.assertEqual(bad["issue"].get("lemma"),"orderStep",bad["issue"])
        self.assertNotIn("output",bad)

    def test_domain_and_fuel_errors(self):
        data = self.input_file(-1)
        scalar = self.run_scalar("negative",data)
        model = study(None,self.model.read_text(),self.out/"invalid",entry=self.model,
                      action="evaluate",data_path=data)
        for report in (scalar,model):
            self.assertNotIn("output",report)
            self.assertEqual(report["issue"]["classification"],"input")
            self.assertEqual(report["issue"]["diagnostic"],
                             dict(code="E_RANGE",path="/data/capacity",expected="Nat",actual=-1))
        r = study(None,self.scalar.read_text(),self.out/"fuel",entry=self.scalar,action="run",
                  standard=(*self.standard,[self.input_file(4)]),limit=100,fuel=5)
        self.assertEqual(r["issue"]["classification"],"budget")
        self.assertEqual(r["issue"]["diagnostic"]["code"],"E_FUEL")
        self.assertNotIn("output",r)
        self.assertNotIn("update",[x["op"] for x in load(self.out/"fuel/before.json")["trace"]])

    def test_exact_fit_rejected_by_strict_guard(self):
        src = self.model.read_text().replace("+ 1) <= c,increase","+ 1) < c,increase")
        bad = study(None,src,self.out/"strict",entry=self.model,action="evaluate",
                    data_path=self.input_file(4))
        self.assertEqual(bad["status"],"open")
        self.assertEqual(bad["issue"].get("lemma"),"optimal",bad["issue"])
        self.assertNotIn("output",bad)
