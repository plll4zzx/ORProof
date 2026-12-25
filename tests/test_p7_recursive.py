"""Structural folds, explicit stack execution, and rejected source changes."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof.driver import ROOT, study


class Recursive(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for name in ("Tree","TreeRun","Traversal","BudgetTree","StackBound"):
            p = self.root/(name+".orp")
            p.write_bytes((ROOT/"examples/p7/construction"/p.name).read_bytes())

    def check(self,key,name="TreeRun",source=None,**options):
        entry = self.root/(name+".orp")
        return study(None,entry.read_text() if source is None else source,self.root/key,
                     action=options.pop("action","evaluate"),entry=entry,**options)

    def test_order_and_changed_import(self):
        r = self.check("good")
        self.assertEqual(r.get("output"),dict(count=4,order=[7,3,5,9],
                         stackOrderResult=[7,3,5,9],remaining=0),r.get("issue"))
        path = self.root/"Traversal.orp"
        path.write_text(path.read_text().replace("cons(l,cons(r,rest))","cons(r,cons(l,rest))"))
        stale = self.check("stale",receipt=self.root/"good")
        self.assertNotIn("output",stale)
        bad = self.check("reversed")
        self.assertEqual(bad["issue"].get("lemma"),"stackOrder",bad["issue"])
        self.assertNotIn("output",bad)

    def test_budget(self):
        for n,goal in [(3,None),(2,"stackComplete"),(0,"initialFits")]:
            data = self.root/f"cap{n}.json"
            data.write_text('{"capacity":%d}' % n)
            r = self.check(f"budget{n}","BudgetTree",data_path=data)
            if goal:
                self.assertNotIn("output",r)
                self.assertEqual(r["issue"].get("lemma"),goal,r["issue"])
            else:
                self.assertEqual(r.get("output"),dict(order=[7,3,5,9],sufficient=3),r.get("issue"))

    def test_missing_subtree(self):
        src = (self.root/"Tree.orp").read_text().replace("concatList(l,r)","l")
        r = self.check("lost","Tree",src,action="lemmas")
        self.assertEqual(r["issue"].get("lemma"),"visited",r["issue"])

    def test_invalid_declarations(self):
        src = (self.root/"Tree.orp").read_text()
        for i,(before,after) in enumerate([
                ("T,Self,Self","T,Fn[Self,T],Self"),("empty()","empty(Self)"),
                ("node(T","empty(T"),("node(v,l,r)","node(v,l)"),
                ("node(v,l,r) = 1 + l + r",""),("concatList(l,r)","preorder(t)"),
                ("node(v,l,r)","node(v,l,l)"),("node(v,l,r)","empty(v,l,r)")]):
            with self.subTest(after=after):
                r = self.check(str(i),"Tree",src.replace(before,after,1),action="lemmas")
                self.assertIn("/line/",str(r.get("issue")),r.get("status"))

    def test_missing_reservation(self):
        src = (self.root/"StackBound.orp").read_text().replace("higher(l + 1,r)","higher(l,r)")
        r = self.check("short","StackBound",src,action="lemmas")
        self.assertNotIn("output",r)
        self.assertEqual(r["issue"].get("lemma"),"enough",r["issue"])

    def test_other_type(self):
        src = """math v1
inductive Path
  stop()
  left(Self)
  right(Self)
def distance(p:Path) : Nat = foldData Path p
  stop() = 0
  left(d) = d + 1
  right(d) = d + 2
emit total() : Nat = distance(right(left(right(stop()))))
"""
        r = self.check("other",source=src)
        self.assertEqual(r.get("output"),dict(total=5),r.get("issue"))
