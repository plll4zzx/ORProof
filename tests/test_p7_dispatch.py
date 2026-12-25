"""Compare guarded object updates with an independent whole-order specification."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof.driver import ROOT, study


class Dispatch(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        src = ROOT/"examples/p7/construction"
        for name in ("Stock","Dispatch","Orders","Order"):
            path = src/(name+".orp")
            (self.root/path.name).write_bytes(path.read_bytes())
        self.data = json.loads((src/"stock.json").read_bytes())

    def evaluate(self,key,orders,**kwargs):
        single = type(orders) is int
        entry = self.root/("Order.orp" if single else "Orders.orp")
        payload = {"initial":self.data["initial"],"demand" if single else "requests":orders}
        path = self.root/"data.json"
        path.write_text(json.dumps(payload))
        return study(None,entry.read_text(),self.root/key,action="evaluate",
                     data_path=path,entry=entry,**kwargs)

    def test_prefixes_and_exact_fill(self):
        for i,(orders,qty) in enumerate(((10,0),(11,10),([],10),([4],6),([4,3],3),
                                        ([4,3,5],3),([11,0,10,1],0))):
            r = self.evaluate(str(i),orders)
            self.assertEqual(r["status"],"executed",r.get("issue"))
            self.assertEqual(r["output"]["result"],dict(origin=dict(label=1,qty=qty),
                                                        target=dict(label=2,qty=11-qty)))
            self.assertEqual(r["family"],"open")

    def test_invalid_initial(self):
        self.data["initial"]["origin"]["qty"] = -1
        r = self.evaluate("negative",[])
        self.assertEqual(r["issue"]["lemma"],"valid")
        self.assertNotIn("output",r)

    def test_strict_guard_and_stale_proof(self):
        r = self.evaluate("good",10)
        self.assertEqual(r["status"],"executed",r.get("issue"))
        path = self.root/"Dispatch.orp"
        text = path.read_text()
        path.write_text(text.replace("chooseWhen(units(n) <=","chooseWhen(units(n) <"))
        old = self.evaluate("old",10,receipt=self.root/"good")
        self.assertEqual(old["issue"]["stage"],"replay")
        bad = self.evaluate("bad",10)
        self.assertEqual(bad["issue"]["lemma"],"filled")
        self.assertNotIn("output",bad)

    def test_unconditional_transfer(self):
        path = self.root/"Dispatch.orp"
        path.write_text(path.read_text().replace("move(s,units(n)),s)","move(s,units(n)),move(s,units(n)))"))
        r = self.evaluate("unconditional",[11])
        self.assertEqual(r["status"],"open")
        self.assertNotIn("output",r)
        self.assertIn("math.retained",json.loads((self.root/"unconditional/feedback.json").read_bytes())["direct"])
