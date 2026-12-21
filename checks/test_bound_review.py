"""Regression-bound evidence must fail closed when separated from its registered input."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from . import bound_review as bound
from .acceptance import decision


class BoundReview(unittest.TestCase):
    def test_reject_before_extraction(self):
        raw = (bound.BASE/"review.zip").read_bytes()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for bad in (raw[:-1],raw+b" "):
                with self.assertRaisesRegex(ValueError,"unexpected review archive"):
                    bound.unpack(bad,root)
                self.assertEqual(list(root.iterdir()),[])

    def test_review_chain_preserves_pending_items(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            bound.unpack((bound.BASE/"review.zip").read_bytes(),root)
            report = bound.inspect(root,"safety",bound.SAFETY)
            bound.reconstruct(root,report)
            final = decision._read(root/("full-"+bound.STAGES[-1][0]+".json"),bound.FINAL)
            for key in ("R02","R22","R44","Q04","S17","baseline"):
                self.assertEqual(final["items"][key]["status"],"PENDING")
            for name in ("full-modeling.json","full-lean-replay.json","full-protocol.observations.json"):
                path = root/name
                raw = path.read_bytes()
                path.write_bytes(raw+b" ")
                with self.subTest(name=name), self.assertRaises(ValueError):
                    bound.reconstruct(root,report)
                path.write_bytes(raw)
