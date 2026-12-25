"""Cross-file changes must invalidate exactly the relevant regenerated proofs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from core.math import load
from orproof.driver import ROOT,study


class Dependencies(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        ex = ROOT/"examples"
        self.standard = (ex/"step_capacity.json",ex/"contracts/family_optimal.json",
                         ex/"analysis/increments.json",[])
        for file in ("Batch","Pairs","batches","increments"):
            name = file+".orp"
            (self.work/name).write_bytes((ex/"p7/audit"/name).read_bytes())
        self.pairs = self.work/"Pairs.orp"
        self.original = self.pairs.read_text()
        self.old = self.work/"old"

    def check(self,name,entry="Batch",**opts):
        path = self.work/(entry+".orp")
        if entry=="Batch":
            opts["action"] = "lemmas"
        else:
            opts["standard"] = self.standard
        if name!="old":
            opts["previous"] = self.old
        out = self.work/name
        report = study(None,path.read_text(),out,entry=path,limit=100,**opts)
        return report,load(out/"feedback.json")

    def test_shift_and_replay(self):
        base,first = self.check("old")
        self.assertEqual(base["status"],"lemmas_checked")
        (self.old/"Replay.lean").write_text("invalid old Lean")
        self.pairs.write_text(self.original.replace("function","lemma idle(x) = x == x\nfunction"))
        stale,_ = self.check("stale",receipt=self.old)
        self.assertEqual(stale["issue"]["reason"],"revision mismatch")
        r,f = self.check("insert")
        self.assertEqual(r["status"],"lemmas_checked",r.get("issue"))
        self.assertTrue(f["math_work"]["cold_checked"])
        self.assertEqual(f["math_work"]["hits"],["space","grows","extra"])
        self.assertEqual(f["math_work"]["changed"],["idle"])
        self.assertEqual(f["proof_graph"]["math.extra"]["key"],first["proof_graph"]["math.extra"]["key"])
        self.assertEqual(r["declarations"][-1]["use"]["index"],2)
        again,_ = self.check("replay",receipt=self.work/"insert")
        self.assertEqual(again,r)

    def test_premise_and_paths(self):
        self.check("old","increments",action="check")
        self.pairs.write_text(self.original.replace("0 <= n","1 <= n"))
        r,f = self.check("premise","increments")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(f["math_work"]["changed"],["grows","extra"])
        self.assertEqual(f["math_work"]["hits"],["space"])
        self.assertTrue(f["math_work"]["cold_checked"] and f["cold_checked"])
        self.assertTrue(f["work"]["hits"])
        self.pairs.write_text(self.original.replace("2 * n","(2 * n)"))
        r,f = self.check("changed","increments")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(f["work"]["hits"],[])

    def test_unrelated_and_equal_expansion(self):
        base = self.original+"lemma idle(x) = x == x\n"
        self.pairs.write_text(base)
        old,_ = self.check("old","batches",action="check")
        self.pairs.write_text(base.replace("x == x","x <= x"))
        r,f = self.check("unrelated","batches")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(f["math_work"]["changed"],["idle"])
        self.assertTrue(f["math_work"]["cold_checked"] and f["cold_checked"])
        self.assertEqual(f["work"]["sections"],list(range(5)))
        self.pairs.write_text(base.replace("2 * n","(2 * n)"))
        r,g = self.check("function","batches")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(old["lowered"],r["lowered"])
        self.assertNotEqual(old["revision"],r["revision"])
        self.assertEqual(g["math_work"]["hits"],["idle"])
        self.assertEqual(g["math_work"]["changed"],["space","grows","extra"])
        self.assertEqual(g["work"]["changed"],[0,1,2,3])
        self.assertEqual(g["work"]["hits"],["cut4"])
        self.assertTrue(g["math_work"]["cold_checked"] and g["cold_checked"])
        for i in range(5):
            name = "cut"+str(i)
            node = g["proof_graph"][name]
            self.assertEqual("math.space" in node["depends"],i!=4)
            self.assertEqual(f["proof_graph"][name]["key"]==node["key"],i==4)

    def test_failed_root_and_failed_shared(self):
        batch = self.work/"Batch.orp"
        batch.write_text(batch.read_text()+"lemma copy(n) when 0 <= n = n <= space[n] using grows(n)\n")
        base = self.original+"lemma idle(x) = x == x\n"
        self.pairs.write_text(base)
        self.check("old","batches",action="check")
        self.pairs.write_text(base.replace("2 * n","0 - n"))
        r,f = self.check("failure","batches")
        self.assertEqual(r["status"],"open")
        self.assertTrue(f["math_work"]["cold_checked"])
        self.assertEqual(f["math_work"]["hits"],["idle"])
        self.assertEqual(f["direct"],["math.grows","math.extra"])
        self.assertEqual(f["blocked"],["math.copy"])
        self.assertFalse((self.work/"failure/family.json").exists())
        self.old = self.work/"failure"
        self.pairs.write_text(self.pairs.read_text().replace("x == x","x <= x"))
        r,f = self.check("invalid","batches")
        self.assertEqual(r["status"],"open")
        self.assertEqual(f["math_work"]["hits"],[])
        self.assertIn("parent_status",f["math_work"])
        self.assertFalse((self.work/"invalid/family.json").exists())
