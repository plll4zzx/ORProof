"""Independent update equations catch a bad write even if overwritten before exit."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import load
from orproof.construction import Builder
from orproof.driver import study


SOURCE = """math v1
object Cell(count:Int)
machine reset() : Cell
  state tmp = Cell(7)
  update count = count(tmp) + 1
  update count = 0
emit result() : Int = count(reset())
"""


class UpdatePlan(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)

    def test_every_operation(self):
        r = study(None,SOURCE,self.out/"full",action="evaluate")
        self.assertEqual(r.get("output"),dict(result=0),r.get("issue"))
        for j in range(4):
            name = f"updateEq1_{j}"
            self.assertIn(name,r["instance_goals"])
            self.assertIn("host_"+name,r["evaluation_axioms"])

    def test_overwritten_write(self):
        original = Builder.machine
        def faulty(builder,*args):
            run,item = original(builder,*args)
            self.assertIn("+ (1)",item["value"])
            item["value"] = item["value"].replace("+ (1)","+ (2)")
            return run,item
        with patch.object(Builder,"machine",faulty):
            r = study(None,SOURCE,self.out/"fault",action="evaluate")
        self.assertEqual(r["status"],"open")
        self.assertNotIn("stateEq1",r["math_errors"])
        self.assertEqual(r["issue"].get("obligation"),"updateEq1_1",r["issue"])
        self.assertEqual(r["issue"]["source"]["line"],5)
        self.assertEqual(r["issue"]["field"],"count")
        self.assertIn("math.reset",load(self.out/"fault/feedback.json")["direct"])
        self.assertNotIn("output",r)

    def test_replaced_initial(self):
        original = Builder.machine
        def faulty(builder,*args):
            run,item = original(builder,*args)
            item["value"] = item["value"].replace("(7)","(9)")
            return run,item
        with patch.object(Builder,"machine",faulty):
            r = study(None,SOURCE,self.out/"initial",action="evaluate")
        self.assertEqual(r["issue"].get("obligation"),"updateEq1_0",r["issue"])
        self.assertEqual(r["issue"]["step"],"state")
        self.assertEqual(r["issue"]["source"]["line"],4)
        self.assertNotIn("output",r)

    def test_appended_noop(self):
        original = Builder.machine
        def faulty(builder,*args):
            run,item = original(builder,*args)
            self.assertTrue(item["value"].endswith("])"))
            item["value"] = item["value"][:-2]+", (fun st => st)])"
            return run,item
        with patch.object(Builder,"machine",faulty):
            r = study(None,SOURCE,self.out/"extra",action="evaluate")
        self.assertEqual(r["issue"].get("obligation"),"updateEq1_3",r["issue"])
        self.assertEqual(r["issue"]["step"],"length")
        self.assertNotIn("output",r)
