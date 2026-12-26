"""Generic packing cuts. No solver or benchmark download is required."""
import json
from unittest import TestCase

from orproof import packing, packing_proposal


MODEL = b"""NAME warehouse
ROWS
 N cost
 L AB
 L BC
 L AC
COLUMNS
 m 'MARKER' 'INTORG'
 a cost -1 AB 1
 a AC 1
 b cost -1 BC 1
 b AB 1
 c cost -1 BC 1
 c AC 1
 m 'MARKER' 'INTEND'
RHS
 rhs AB 1 BC 1
 rhs AC 1
BOUNDS
 UP u a 1
 UP u b 1
 UP u c 1
ENDATA
"""
POINT = b"=obj= -1\na 1\n"


def cert(model=MODEL,weight=-1,sources=None):
    return json.dumps(dict(model_sha256=packing.digest(model),scale=1,weights={},
                           triangles=[[sources or ["AB","BC","AC"],weight]])).encode()


class Packing(TestCase):
    def test_detect_and_replay(self):
        rows,terms,rhs,_ = packing_proposal.parse(MODEL)
        self.assertEqual(packing_proposal.supports(rows,rhs,terms),{(0,1,2):("AB","BC","AC")})
        result = packing.check(MODEL,POINT,cert())
        self.assertEqual((result["lower"],result["upper"],result["gap"]),(-1,-1,0))
        self.assertEqual(result["original_model_kernel_proof"],"open")

    def test_binding(self):
        with self.assertRaisesRegex(ValueError,"another model"):
            packing.encode(cert(),MODEL+b"\n")
        with self.assertRaisesRegex(ValueError,"duplicate key"):
            packing.encode(b'{"scale":1,"scale":2}',MODEL)
        with self.assertRaisesRegex(ValueError,"invalid row"):
            packing.encode(cert(sources=["a\nb","BC","AC"]),MODEL)

    def test_invalid_cut(self):
        for old,new,reason in [(b"rhs AC 1",b"rhs AC 2","unit packing row"),
                               (b"c AC 1",b"c AC -1","unit packing coefficient"),
                               (b"UP u c 1",b"UP u c 1\n LO u c -1","negative packing domain")]:
            model = MODEL.replace(old,new)
            self.assertNotEqual(model,MODEL)
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError,reason):
                packing.check(model,POINT,cert(model))
        with self.assertRaisesRegex(ValueError,"invalid triangle weight"):
            packing.check(MODEL,POINT,cert(weight=1))
        with self.assertRaisesRegex(ValueError,"repeated triangle source"):
            packing.check(MODEL,POINT,cert(sources=["AB","AB","BC"]))
