"""The generic fold must agree with the datatype recursor even on unvisited branches."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from orproof.construction import Builder
from orproof.driver import study


SOURCE = """math v1
inductive Expr[A,B]
  literal(A)
  join(Self,B,Self)
  unary(Self)
def size[A,B](tree:Expr[A,B]) : Nat = foldData Expr tree
  literal(x) = 1
  join(l,op,r) = 1 + l + r
  unary(x) = x + 1
def tiny() : Expr[Int,Bool] = literal(7)
emit result() : Nat = size(tiny())
"""


class FoldAgreement(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_arbitrary_handlers(self):
        r = study(None,SOURCE,self.root/"base",action="evaluate")
        self.assertEqual(r.get("output"),dict(result=1),r.get("issue"))
        self.assertEqual(r["fold_correspondence"],["Expr"])
        for name in ("foldEq0","host_foldEq0"):
            self.assertIn(name,r["evaluation_axioms"])
        self.assertNotIn("state_correspondence",r)
        changed = SOURCE.replace("literal(7)","unary(literal(7))")
        stale = study(None,changed,self.root/"changed",action="evaluate",receipt=self.root/"base")
        self.assertNotIn("fold_correspondence",stale)
        self.assertNotIn("output",stale)

    def test_flipped_children(self):
        original = Builder.inductive
        def broken(builder,*args):
            variants,data,item = original(builder,*args)
            before = "(visit a0) a1 (visit a2)"
            self.assertIn(before,item["structure"])
            item["structure"] = item["structure"].replace(before,"(visit a2) a1 (visit a0)")
            return variants,data,item
        with patch.object(Builder,"inductive",broken):
            r = study(None,SOURCE,self.root/"fault",action="evaluate")
        self.assertEqual(r["status"],"open")
        self.assertEqual(r["issue"].get("obligation"),"foldEq0",r["issue"])
        self.assertEqual(r["issue"]["definition"],"Expr")
        self.assertNotIn("output",r)
        self.assertNotIn("fold_correspondence",r)
