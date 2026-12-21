"""Review frozen P2 measurements against independent scheduling and packing checks."""
from copy import deepcopy
import unittest

from . import criteria_review, program_review
from .acceptance import candidate,decision


class ProgramReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = candidate.EVIDENCE/"bcee359"/"programs.json"
        cls.path = path
        cls.pin = "7a89b56f0097b2606f1d9b59defa6ae858feec8be8f8848eaf9c47ea53cac17e"
        cls.record = decision._read(path,cls.pin)
        registry = {k:dict(tests=tests) for k,tests in cls.record["registered"]["groups"].items()}
        cls.report = dict(binding=cls.record["binding"],review_sha256=cls.record["prior"],
                          criteria=dict(packages={k:v for k,v in registry.items() if k.startswith("P")},
                                        requirements={k:v for k,v in registry.items() if k.startswith("R")}))

    def test_frozen_results(self):
        result = criteria_review.verify(program_review,self.record,self.report)
        self.assertEqual(set(result),set(program_review.ITEMS))
        self.assertEqual(self.record["registered"]["result"]["ran"],34)
        self.assertEqual(program_review.optimum([2,3,4,5,9],[3,4,5,8,10],10),(15,[[1,1,0,1,0]]))

    def test_unrelated_or_modified_receipt(self):
        for path,value in (
            (("prior",),"0"*64),
            (("source","program_observations.py"),"1"*64),
            (("registered","result","ran"),33),
            (("results","R11","reason"),"changed"),
            (("binding","commit"),"2"*40),
        ):
            data = deepcopy(self.record)
            target = data
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                criteria_review.verify(program_review,data,self.report)

    def test_cannot_replace_a_pending_reason_or_prior_failure(self):
        report = dict(self.report,items={})
        for status in ("PENDING","FAILED"):
            prior = dict(binding=self.record["binding"],items={"P2-01":dict(status=status,reason="prior finding")})
            with self.subTest(status=status), self.assertRaisesRegex(ValueError,"already reviewed"):
                criteria_review.populate(program_review,prior,report,self.path,self.pin)
            self.assertEqual(prior["items"]["P2-01"]["reason"],"prior finding")

    def test_no_promotion_or_missing_charges(self):
        for path,value in (
            (("schedule","all_paths",0),"instance_checked"),
            (("schedule","fixed",1),True),
            (("schedule","prefix",1),2),
            (("schedule","leaks",0,1),1),
            (("schedule","charges",0,1),0),
            (("schedule","rank",1),"/body/0"),
            (("schedule","parallel","m"),[0,0]),
            (("pack","excess",1,2),True),
            (("pack","costs",5,1),65),
            (("pack","sample",0),"proved"),
            (("pack","programs","boxes","task"),"3"*64),
            (("pack","programs","knapsack","answer","x"),[1,1,1,1,1]),
            (("pack","programs","knapsack_dp","complexity"),"polynomial"),
            (("pack","programs","knapsack_dp","wall_ns","execute"),-1),
            (("pack","cutoff",0),"execution_checked"),
            (("pack","branch",0),"accepted"),
        ):
            facts = deepcopy(self.record["facts"])
            target = facts
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                program_review.assess(facts)
