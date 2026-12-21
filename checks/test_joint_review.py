"""Adversarial replay of the cross-model and method discovery review."""
from copy import deepcopy
import unittest

from . import criteria_review,joint_review as review
from .acceptance import candidate,decision


class JointReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = decision._read(candidate.EVIDENCE/"bcee359"/"joint.json",
                                    "71c092d027089ea81e27bf125fe6afbb0b6774cc0ab99f93bec0f0af1944f04d")
        registry = {k:dict(tests=tests) for k,tests in cls.record["registered"]["groups"].items()}
        cls.report = dict(binding=cls.record["binding"],review_sha256=cls.record["prior"],
                          criteria=dict(packages={k:v for k,v in registry.items() if k.startswith("P")},
                                        requirements={k:v for k,v in registry.items() if k.startswith("R")}))

    def test_registered_and_open(self):
        result = criteria_review.verify(review,self.record,self.report)
        self.assertEqual(set(result),set(review.ITEMS))
        self.assertEqual(self.record["registered"]["result"]["ran"],43)
        self.assertEqual([k for k,r in result.items() if "gap" in r],["R44"])
        data = deepcopy(self.record)
        del data["results"]["R44"]["gap"]
        with self.assertRaisesRegex(ValueError,"different conclusions"):
            criteria_review.verify(review,data,self.report)

    def test_independent_costs(self):
        self.assertEqual(review.production(0),[14,2])
        self.assertEqual(review.production(5),[19,2])
        self.assertEqual(review.triangle()[1][3],{"rat":[5,2]})

    def test_proposals_cannot_close_goals(self):
        for path,value in (
            (("cover","task",1),False),
            (("cover","task",2,1,"amount"),3),
            (("cover","proofs",2,0),"suggested"),
            (("cover","proofs",2,2),[0,1,0]),
            (("cover","proofs",2,5),"family"),
            (("cover","withdrawn",1),"proved"),
            (("fee","after",1),[14,2]),
            (("fee","change",2),"accepted"),
            (("knowledge","results",1,0),"proved"),
            (("knowledge","shared",1),False),
            (("knowledge","forged"),"accepted"),
            (("study","transfer",4),0),
            (("study","missing",1),"proposed"),
            (("study","tight",4),7),
            (("study","improvement",2),"program"),
            (("study","attempts",0),"parameterizable"),
            (("study","controls",1,1),False),
            (("study","coarse",1),"winner"),
        ):
            facts = deepcopy(self.record["facts"])
            target = facts
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                review.assess(facts)
