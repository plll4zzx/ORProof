"""Mutating an agent's permissions, measurements or replay must invalidate review."""
from copy import deepcopy
import unittest

from . import criteria_review,protocol_review as review
from .acceptance import candidate,decision


class ProtocolReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = decision._read(candidate.EVIDENCE/"bcee359"/"protocol.json",
                                    "33203f695ee297cb8e3cb62241dd4d647addfe1f86e10c7eb80f7493468d220b")
        registry = {k:dict(tests=tests) for k,tests in cls.record["registered"]["groups"].items()}
        cls.report = dict(binding=cls.record["binding"],review_sha256=cls.record["prior"],
                          criteria=dict(packages={k:v for k,v in registry.items() if k.startswith("P")},
                                        requirements={k:v for k,v in registry.items() if k.startswith(("R","Q"))}))

    def test_registered(self):
        result = criteria_review.verify(review,self.record,self.report)
        self.assertEqual(set(result),set(review.ITEMS))
        self.assertEqual(self.record["registered"]["result"]["ran"],51)
        self.assertEqual([k for k,v in result.items() if "gap" in v],["Q04"])
        self.assertEqual(review.actions(),[[1,1],[2]])

    def test_corrupted_session(self):
        for path,value in (
            (("edit","denied","reference",2),False),
            (("edit","stale",0),"ok"),
            (("edit","change",4),False),
            (("edit","explain",0),["reference"]),
            (("incremental","choices",1),[1,1]),
            (("incremental","status",2),"different"),
            (("incremental","reuse",3),True),
            (("incremental","hot","goals"),6),
            (("incremental","cold","peak_worker_bytes"),True),
            (("incremental","cold","kernel_calls"),0),
            (("incremental","invalid","rule",0),7),
            (("incremental","invalid","trust",2),"proved"),
            (("repair","paused",2),[]),
            (("repair","failed",3),1),
            (("repair","resumed",2),False),
            (("repair","resumed",7),"proved"),
            (("repair","regression",0),"instance_checked"),
            (("research","counterexample","p"),[2,1,1]),
            (("research","resumed",0),False),
            (("research","threshold"),{"rat":[1,2]}),
            (("research","bounds",3),{"rat":[1,3]}),
            (("research","bounds",6),["kernel"]),
        ):
            facts = deepcopy(self.record["facts"])
            target = facts
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                review.assess(facts)
