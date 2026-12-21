"""Independent regression tests for sufficient sets, counterexamples and admission."""
from copy import deepcopy
from fractions import Fraction
import unittest

from . import criteria_review,synthesis_review as review
from .acceptance import candidate,decision


class SynthesisReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = decision._read(candidate.EVIDENCE/"bcee359"/"synthesis.json",
                                    "ac9b9a63cf52b105f05a4c5882ee0dbad85218c4794aa2b0a59157344164be68")
        registry = {k:dict(tests=tests) for k,tests in cls.record["registered"]["groups"].items()}
        cls.report = dict(binding=cls.record["binding"],review_sha256=cls.record["prior"],
                          criteria=dict(packages={k:v for k,v in registry.items() if k.startswith("P")},
                                        requirements={k:v for k,v in registry.items() if k.startswith("R")}))

    def test_boundaries(self):
        rows = review.conditions()
        for row in rows:
            r = Fraction(*row[0]["rat"])
            for i in range(61):
                t = Fraction(i,60)
                covered = any(Fraction(*lo["rat"])<=t<=Fraction(*hi["rat"]) for lo,hi in row[3])
                self.assertEqual(covered,max(1+t/2,2-t)<=r)
        self.assertEqual(review.outcomes([]),{():0})
        self.assertEqual(review.outcomes([1,1,2]),{(0,1,1):2,(1,0,0):2})

    def test_frozen_record(self):
        result = criteria_review.verify(review,self.record,self.report)
        self.assertEqual(set(result),set(review.ITEMS))
        self.assertEqual(self.record["registered"]["result"]["ran"],27)

    def test_cannot_reassign_results(self):
        for path,value in (
            (("parameters","points",0,5),True),
            (("parameters","points",1,1),"necessary"),
            (("parameters","points",2,3,0,0),{"rat":[2,3]}),
            (("parameters","sources","largeLeft",0),[]),
            (("parameters","withdrawn",1),"accepted"),
            (("queue","path",2,3),review.BASE),
            (("queue","prefix",3),False),
            (("queue","helper",1),"proved"),
            (("queue","abstract",1),True),
            (("queue","witness",3),"accepted"),
            (("selection","stop",3),"impossible"),
            (("selection","policy","limits","candidates"),6),
            (("selection","policy","training",0),review.HOLD_IDS[0]),
            (("selection","ranking",0),review.FIXED),
            (("selection","selected"),[review.FIXED]),
            (("selection","proofs",review.FIXED,"check",2),review.PROGRAMS[review.WINNER]),
            (("selection","proofs",review.WINNER,"paths",0,0,1),1),
            (("selection","trials",review.WINNER,"paths",0),[[7,198]]),
            (("selection","blocked",2),2),
        ):
            facts = deepcopy(self.record["facts"])
            target = facts
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                review.assess(facts)
