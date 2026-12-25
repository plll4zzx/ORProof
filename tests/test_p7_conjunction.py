"""Candidate pools and global path certificates have deliberately different scopes."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof.driver import ROOT, study


class Conjunction(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.entry = ROOT/"examples/p7/construction/PathRun.orp"
        self.src = self.entry.read_text()

    def check(self,key,source,action="evaluate"):
        return study(None,source,self.root/key,entry=self.entry,action=action)

    def test_direct_and_indirect(self):
        first = self.check("first",self.src)
        self.assertEqual(first.get("output"),dict(through=[1],pathCost=5,directCost=9),first.get("issue"))
        cheaper = self.src.replace("2,9,chooseWhen","2,4,chooseWhen")
        no_proof = self.check("old-label",cheaper)
        self.assertEqual(no_proof["issue"].get("lemma"),"dual",no_proof["issue"])
        self.assertNotIn("output",no_proof)
        repaired = self.check("new-label",cheaper.replace("1,2,5))","1,2,4))"))
        self.assertEqual(repaired.get("output"),dict(through=[],pathCost=4,directCost=4),
                         repaired.get("issue"))

    def test_optimal_in_pool_only(self):
        src = self.src.replace("cons(cons(1,nil()),cons(cons(3,nil()),nil()))","nil()")
        bad = self.check("empty",src)
        self.assertEqual(bad["issue"].get("lemma"),"equal",bad["issue"])
        self.assertNotIn("output",bad)

    def test_reject_invalid_selection(self):
        pick = (self.entry.parent/"Pick.orp").read_text()
        bad = self.check("broken",pick.replace("violations(item) == 0 and ",""),"lemmas")
        self.assertEqual(bad["issue"].get("lemma"),"retained",bad["issue"])

    def test_fresh_projections(self):
        src = """math v1
theorem project(p:Prop,q:Prop) when p and q = p by
  separate premise as lhs,rhs
  exact lhs
"""
        self.assertEqual(self.check("good",src,"lemmas")["status"],"lemmas_checked")
        for i,fault in enumerate(["lhs,lhs","lhs,p","premise,rhs"]):
            bad = self.check(f"collision{i}",src.replace("lhs,rhs",fault),"lemmas")
            self.assertEqual(bad["issue"]["stage"],"parse")
        bad = self.check("wrong",src.replace("when p and q","when p"),"lemmas")
        self.assertEqual(bad["issue"].get("step"),"separate",bad["issue"])
