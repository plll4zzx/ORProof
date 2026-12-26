"""External records are checked on both sides of the Lean execution boundary."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from formal import kernel
from orproof.driver import ROOT, study


class ExternalObjects(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        examples = ROOT/"examples/p7/construction"
        self.entry = examples/"ReadStock.orp"
        self.text = (examples/"stock.json").read_text()

    def evaluate(self, key, text, **kwargs):
        path = self.root/"data.json"
        path.write_bytes(text.encode())
        return study(None,self.entry.read_text(),self.root/key,action="evaluate",
                     entry=self.entry,data_path=path,**kwargs)

    def test_round_trip_and_replay(self):
        for i,orders in enumerate(([],[4],[4,3,5])):
            data = dict(json.loads(self.text),requests=orders)
            r = self.evaluate(str(i),json.dumps(data))
            self.assertEqual(r["status"],"executed",r.get("issue"))
            self.assertEqual(r["output"],dict(before=data["initial"],orders=orders,
                moved=dict(origin=dict(label=1,qty=6),target=dict(label=2,qty=5))))
            self.assertEqual(r["family"],"open")
        same = self.evaluate("again",json.dumps(data),receipt=self.root/"2")
        self.assertEqual(r,same)
        for key,text in (("bytes",self.text),("value",self.text.replace("10","11"))):
            bad = self.evaluate(key,text,receipt=self.root/"2")
            self.assertNotEqual(bad["revision"],r["revision"])
            self.assertEqual(bad["issue"]["stage"],"replay")
            self.assertNotIn("output",bad)

    def test_invalid_inputs(self):
        for i,(old,new,path) in enumerate((
            ('"qty": 10','"qty": 1, "qty": 10',"initial/origin/qty"),
            ('"qty": 10','"qty": false',"initial/origin/qty"),
            ('"label": 2,','',"initial/target/label"),
            ('"label": 2','"label": 2, "z": 0',"initial/target/z"),
            ('[4, 3','[4, -3',"requests/1"),
            ('[4, 3','[4, true',"requests/1"),
        )):
            with self.subTest(path=path):
                r = self.evaluate(str(i),self.text.replace(old,new))
                self.assertEqual(r["issue"]["diagnostic"]["path"],"/data/"+path)
                self.assertEqual(r["issue"]["classification"],"input")
                self.assertFalse((self.root/str(i)/"Replay.lean").exists())

    def test_forged_nested_result(self):
        real = kernel.audited_module
        def forge(root,source,names):
            status,axioms,log = real(root,source,names)
            if "#eval" in source:
                self.assertIn('"qty":6',log)
                log = log.replace('"qty":6','"qty":7')
            return status,axioms,log
        with patch.object(kernel,"audited_module",forge):
            r = self.evaluate("forged",self.text)
        self.assertEqual(r["issue"]["reason"],"unproved execution output")
        self.assertNotIn("output",r)
