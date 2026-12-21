"""The P4 reviewer must detect invalid transfers even with plausible objective values."""
from copy import deepcopy
import unittest

from . import algorithm_review,criteria_review
from .acceptance import candidate,decision


class AlgorithmReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = candidate.EVIDENCE/"bcee359"/"algorithms.json"
        cls.record = decision._read(path,"4d288e414e1b40ebdf538551e4a2360f9795c81696ae2fb84f7a19d5e15c0ab8")
        registry = {k:dict(tests=tests) for k,tests in cls.record["registered"]["groups"].items()}
        cls.report = dict(binding=cls.record["binding"],review_sha256=cls.record["prior"],
                          criteria=dict(packages={k:v for k,v in registry.items() if k.startswith("P")},
                                        requirements={k:v for k,v in registry.items() if k.startswith("R")}))

    def test_frozen_results(self):
        result = criteria_review.verify(algorithm_review,self.record,self.report)
        self.assertEqual(set(result),set(algorithm_review.ITEMS))
        self.assertEqual(self.record["registered"]["result"]["ran"],49)
        self.assertEqual(algorithm_review.allocation_scores(),([[14,2],1000,15],[10,2],[18,2]))
        self.assertEqual(algorithm_review.flow_minimum(),(16,{"f":[3,1,2,1,3]}))

    def test_tampered_dependency(self):
        for key in ("prior","tests_sha256","source","binding"):
            data = deepcopy(self.record)
            data[key] = {}
            with self.subTest(key=key), self.assertRaises(ValueError):
                criteria_review.verify(algorithm_review,data,self.report)

    def test_independent_claims(self):
        for path,value in (
            (("search","trees","schedule-fast",1),"optimal"),
            (("search","trees","impossible-exact",1),"unknown"),
            (("search","ties",1,"x"),True),
            (("pack","paths","boxes",0),"f"*64),
            (("pack","reuse",1),True),
            (("lp","bounds","lower"),15),
            (("lp","dual",0,"rat",0),3),
            (("lp","point"),{"x":[1,1,0,1,0]}),
            (("tour","local",4),"proved"),
            (("tour","local",2),4),
            (("chain","partial",1),{"x":1}),
            (("chain","loss",1,"offset"),0),
            (("chain","exact",2,0),19),
            (("backend","solver",1),False),
            (("backend","fractional",4,"lower"),16),
            (("backend","interval",2),{"x":0}),
            (("backend","rejected",4),"feasible"),
            (("linear","certificate"),"0"*64),
            (("linear","denied"),"accepted"),
            (("allocation","routes","restrict_routes",1),[18,2]),
            (("allocation","routes","omit_deadlines",2),[10,2]),
            (("allocation","changed"),"matched"),
            (("allocation","ns","unit_flow/check"),True),
        ):
            facts = deepcopy(self.record["facts"])
            target = facts
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                algorithm_review.assess(facts)
