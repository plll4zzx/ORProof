"""Universal guarantees and a fixed-charge reformulation, using no model-specific checker."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof.driver import ROOT, study


class UniversalDomain(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        self.src = ROOT/"examples/p7/construction"

    def check(self,key,name,source=None,action="lemmas"):
        entry = self.src/(name+".orp")
        return study(None,source or entry.read_text(),self.out/key,entry=entry,action=action)

    def test_roundtrip_and_missing_link(self):
        r = self.check("weak","WeakCharge",action="evaluate")
        self.assertEqual(r.get("output"),dict(transformed=5,recovered=0),r.get("issue"))
        names = {d["name"]:d["dependencies"] for d in r["declarations"]}
        for lemma in ("forward","forwardValue","recover"):
            self.assertIn(lemma,names["transfer"])
        self.assertIn("recover",names["reflect"])
        src = (self.src/"Charge.orp").read_text().replace("active(s) <= amount(s) and ","",1)
        bad = self.check("missing","Charge",src)
        self.assertEqual(bad["status"],"open")
        self.assertEqual(bad["issue"].get("lemma"),"forward",bad["issue"])
        self.assertEqual(bad["issue"]["step"],"change")
        # Restate the proof goals for the relaxed constraints as well.
        src = src.replace("chooseWhen(0 < x,1,0) <= x and ","")
        src = src.replace("active(s) <= amount(s) and ","")
        lost = self.check("relaxed","Charge",src)
        self.assertEqual(lost["issue"].get("lemma"),"recover",lost["issue"])
        self.assertEqual(lost["issue"]["step"],"omega")

    def test_same_optimum_does_not_certify_all_values(self):
        entry = self.src/"SameAnswer.orp"
        src = entry.read_text()
        good = self.check("strict","SameAnswer",src,"evaluate")
        self.assertEqual(good.get("output"),dict(transformed=5,recovered=0,originalBest=0,encodedBest=0),
                         good.get("issue"))
        wrong = src.replace("when encoded(t,s)", "when weakened(t,s)")
        bad = study(None,wrong,self.out/"invalid",entry=entry,action="evaluate",previous=self.out/"strict")
        self.assertEqual(bad["status"],"open")
        self.assertEqual(bad["issue"].get("lemma"),"allValues",bad["issue"])
        self.assertNotIn("output",bad)
        self.assertNotEqual(bad["revision"],good["revision"])
        replay = study(None,wrong,self.out/"stale",entry=entry,action="evaluate",receipt=self.out/"strict")
        self.assertEqual(replay["issue"]["stage"],"replay")
        self.assertNotIn("output",replay)
        fixed = study(None,src,self.out/"fixed",entry=entry,action="evaluate",previous=self.out/"invalid")
        self.assertEqual(fixed["revision"],good["revision"])
        self.assertEqual(fixed.get("output"),good["output"],fixed.get("issue"))
        self.assertEqual(fixed["parent"],bad["revision"])
        self.assertEqual(fixed["family"],"open")

    def test_zero_lower_bound(self):
        report = self.check("base","BoundRun")
        self.assertEqual(report["status"],"lemmas_checked",report.get("issue"))
        src = (self.src/"BoundRun.orp").read_text().replace("objective,0,2)","objective,1,2)")
        bad = self.check("positive","BoundRun",src.replace("objective,0,0,2)","objective,1,0,2)"))
        self.assertEqual(bad["issue"].get("lemma"),"zeroFactor",bad["issue"])

    def test_scoped_domains(self):
        src = """math v1
theorem nested[T]() = forEvery(List[T],xs,forEvery(Nat,n,length(xs) <= length(xs) + n)) by
  intro items
  intro offset
  omega
"""
        r = self.check("nested","Scope",src)
        self.assertEqual(r["status"],"lemmas_checked",r.get("issue"))
        for i,body in enumerate(["forEvery(Nat,x,x == x)","forEvery(Nat,y,y == y) and y == x",
                                 "forEvery(Unknown,y,y == y)","forEvery(Nat,1,x == x)"]):
            source = f"math v1\ndef illegal(x:Nat) : Prop = {body}\n"
            bad = self.check(f"bad{i}","Scope",source)
            self.assertEqual(bad["issue"]["stage"],"parse",bad["issue"])
            self.assertFalse((self.out/f"bad{i}/Replay.lean").exists())

    def test_external_candidate(self):
        entry = self.src/"ShipRun.orp"
        path = self.src/"shipment.json"
        good = study(None,entry.read_text(),self.out/"good",entry=entry,action="evaluate",data_path=path)
        self.assertEqual(good.get("output"),dict(originalQuantity=3,originalCost=11,encodedCost=11,
                         rebuilt=dict(amount=3,active=1)),good.get("issue"))
        self.assertEqual(good["family"],"open")
        for q,bit in [(0,1),(3,0),(5,1),(3,2)]:
            data = self.out/f"input{q}{bit}.json"
            data.write_text(path.read_text().replace('"amount": 3',f'"amount": {q}')
                            .replace('"active": 1',f'"active": {bit}'))
            bad = study(None,entry.read_text(),self.out/f"bad{q}{bit}",entry=entry,
                        action="evaluate",data_path=data)
            self.assertEqual(bad["issue"].get("lemma"),"valid",bad["issue"])
            self.assertNotIn("output",bad)

    def test_half_unit_relaxation(self):
        entry = self.src/"RoundRun.orp"
        for n,x in [(0,0),(1,1),(4,2),(5,3)]:
            data = self.out/f"demand{n}.json"
            data.write_bytes(('{"demand":%d}' % n).encode())
            r = study(None,entry.read_text(),self.out/f"round{n}",entry=entry,
                      action="evaluate",data_path=data)
            self.assertEqual(r.get("output"),dict(scaledLower=n,integerCount=x,scaledCost=2*x),
                             r.get("issue"))

    def test_invalid_rounding_and_factor(self):
        src = (self.src/"Rounding.orp").read_text()
        for key,before,after,lemma in [
                ("extra","acc < i + 1","acc <= i + 1","tight"),
                ("small","when 2 <= n","when 1 <= n","threeHalves"),
                ("den",",3,2)",",3,0)","ratioFive")]:
            with self.subTest(key=key):
                bad = self.check(key,"Rounding",src.replace(before,after))
                self.assertEqual(bad["issue"].get("lemma"),lemma,bad.get("issue"))
