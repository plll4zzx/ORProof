"""Check small projections and require a kernel failure on a disconnected price."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof import packing
from tests.p7 import pricing_replay as pr
from tests.test_p7_price_obligations import CHOOSE, COVER

POINT = b"=obj= 2\ny 1\n"


def choice():
    return dict(model=packing.digest(CHOOSE),cuts=[],prices=[[0,-5]],
                groups=[dict(scale=1,weights=[],form=[[1,-3]])])


def encode(data):
    return json.dumps(data).encode()


class PriceReplay(TestCase):
    def test_invalid_references(self):
        doc = choice()
        for invalid in [dict(groups=[]),dict(prices=[[0,-5],[0,-5]]),dict(prices=[[2,1]]),
                        dict(model=packing.digest(COVER)),dict(groups=[dict(doc["groups"][0],scale=0)]),
                        dict(groups=[dict(doc["groups"][0],form=[[2,1]])]),
                        dict(groups=[dict(doc["groups"][0],weights=[[40,2]])])]:
            with self.assertRaises(ValueError):
                pr.plan(CHOOSE,POINT,encode(dict(doc,**invalid)))

    def test_real_identity(self):
        path = Path(__file__).resolve().parents[1]/"examples/p7/miplib/pricing.json"
        self.assertEqual(packing.digest(path.read_bytes()),
                         "0b3c3351e970836a027d43ba3b6f9b769b6258d246e49ed1694b485f5434f9cb")

    def test_refined_identity_keeps_prices_but_replaces_support(self):
        folder = Path(__file__).resolve().parents[1]/"examples/p7/miplib"
        before = json.loads((folder/"pricing.json").read_bytes())
        raw = (folder/"pricing-refined.json").read_bytes()
        self.assertEqual(packing.digest(raw),
                         "4b0ba3475999740849afd9835a862b0ec7c14ff9bca88a0c50d2a0e163c723a5")
        after = json.loads(raw,object_pairs_hook=packing.unique)
        self.assertEqual(after["model"],before["model"])
        self.assertEqual(after["prices"],before["prices"])
        self.assertNotEqual(after["cuts"],before["cuts"])
        self.assertEqual((len(after["cuts"]),len(after["groups"])),(335,11))

    def test_integer_rounding_and_prices(self):
        triangle = dict(model=packing.digest(COVER),cuts=[],prices=[],
                        groups=[dict(scale=2,weights=[[0,1],[1,1],[2,1]],form=[[0,1],[1,1],[2,1]])])
        for raw,p,doc in [(COVER,b"=obj= 2\nx 1\ny 1\n",triangle),(CHOOSE,POINT,choice())]:
            with TemporaryDirectory() as tmp:
                result = pr.replay(raw,p,encode(doc),Path(tmp)/"cold")
                self.assertEqual((result["lower"],result["upper"]),(2,2))
                self.assertEqual(result["original_model_kernel_proof"],"open")

    def test_missing_negative_cost_rejected_at_root(self):
        doc = choice()
        doc["groups"][0]["form"] = []
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/"broken"
            with self.assertRaisesRegex(ValueError,"proof failed at originalInterval"):
                pr.replay(CHOOSE,POINT,encode(doc),out)
            self.assertIn("is false",(out/"originalInterval.log").read_text(encoding="utf8"))
            self.assertFalse((out/"report.json").exists())
