"""Exercise real bounded requests, Lean state checks and fail-closed prefixes."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from orproof import integer, solve_fold
from orproof.driver import ROOT, study


class SolverFold(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        src = ROOT/"examples/p7/construction"
        self.entry = src/"Split.orp"
        self.data = json.loads((src/"split.json").read_bytes())

    def evaluate(self,key,source=None,**options):
        data = self.root/"data.json"
        data.write_text(json.dumps(self.data))
        return study(None,source or self.entry.read_text(),self.root/key,entry=self.entry,
                     action="evaluate",data_path=data,**options)

    def test_decisions(self):
        r = self.evaluate("run")
        self.assertEqual(r["status"],"executed",r.get("issue"))
        self.assertEqual(r["output"]["result"],r["output"]["baseline"])
        self.assertEqual(r["output"]["result"],dict(origin=dict(label=1,qty=0),
                                                    target=dict(label=2,qty=11)))
        self.assertEqual([p["decision"] for p in r["prefixes"]],[4,3,3])
        self.assertEqual([p["bounds"] for p in r["prefixes"]],[[10,4,4],[6,3,4],[3,5,4]])
        self.assertEqual([c["audit"] for c in r["children"]],["accepted"]*3)
        self.assertEqual([c["prefix_steps"] for c in r["children"]],[0,1,2])
        self.assertEqual(r["family"],"open")
        self.assertTrue((self.root/"run/cost.json").is_file())

    def test_zero_skip_and_budget(self):
        self.data["requests"] = [0,3,4]
        r = self.evaluate("short",request_limit=1)
        self.assertEqual(r["issue"]["classification"],"budget")
        self.assertEqual(r["visits"],[None,0])
        self.assertEqual(r["last_checked_state"]["origin"]["qty"],7)
        self.assertEqual(len(r["children"]),1)
        self.assertNotIn("output",r)

    def test_bad_witness(self):
        def bad(req,solver):
            return dict(schema="orproof.reply.v1",backend="test",request=req["id"],
                        status="optimal",certificate=dict(point=[3],value=3))
        with patch.object(integer,"exchange",bad):
            r = self.evaluate("bad")
        self.assertEqual(r["status"],"open")
        self.assertNotEqual(r["children"][0]["audit"],"accepted")
        self.assertEqual(r["prefixes"],[])
        self.assertEqual(r["last_checked_state"],self.data["initial"])
        self.assertNotIn("output",r)

    def test_changed_transition(self):
        source = self.entry.read_text().replace("move(s,x)","move(s,x + 1)")
        r = self.evaluate("off",source)
        self.assertEqual(r["children"][0]["audit"],"accepted")
        self.assertIn("Prefix1",r["issue"]["reason"])
        self.assertEqual(r["last_checked_state"],self.data["initial"])
        self.assertNotIn("output",r)

    def test_generic_scalar_and_replay(self):
        source = """math v1
input xs() : List[Int]
def seed() : Int = 3
def limits(s:Int, n:Int) : List[Int] = cons(s,cons(n,nil()))
def take(s:Int, n:Int, x:Int) : Int = s - x
def ref(s:Int, n:Int) : Int = chooseWhen(s <= n,0,s - n)
solveFold left() : Int = maximizeBelow(xs,seed,limits,take,ref)
"""
        self.data = {"xs":[5,1]}
        r = self.evaluate("scalar",source)
        self.assertEqual(r["status"],"executed",r.get("issue"))
        self.assertEqual(r["visits"],[0,None])
        self.assertEqual(r["output"],{"left":0})
        self.assertEqual(self.evaluate("same",source,receipt=self.root/"scalar"),r)
        (self.root/"scalar/Prefix1.lean").write_text("changed")
        bad = self.evaluate("tampered",source,receipt=self.root/"scalar")
        self.assertEqual(bad["issue"]["stage"],"replay")
        self.assertNotIn("output",bad)

    def test_reply_and_request_binding(self):
        report = dict(revision="r",children=[],request_limit=3,timeout_ms=1000)
        def decide(bounds):
            return solve_fold.decide(report,None,self.root,dict(line=3),1,3,2,bounds,"prefix")
        with patch.object(integer,"exchange") as exchange:
            for bounds in ([0,2,3],[1,0,2],[1,2,0]):
                self.assertEqual(decide(bounds),(0,None))
            exchange.assert_not_called()
            exchange.return_value = dict(request="previous")
            with self.assertRaisesRegex(ValueError,"request mismatch"):
                decide([3,2])
            for status,cert,error in (("unknown",{"reason":"timeout"},TimeoutError),
                                      ("infeasible",{"method":"omega"},ValueError)):
                exchange.side_effect = lambda req,_: dict(schema="orproof.reply.v1",request=req["id"],
                                                         backend="test",status=status,certificate=cert)
                with self.assertRaises(error):
                    decide([3,2])
