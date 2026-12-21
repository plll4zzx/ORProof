"""Check independent P3 arithmetic, program binding, audit coverage and open verdicts."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from . import criteria_review, theorem_review as review, theorem_replay
from .acceptance import candidate, decision


class TheoremReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = candidate.EVIDENCE/"bcee359"/"theorems.json"
        cls.pin = "d4e40bdc6a15036a9f0c1143d608847f09156207e251318576cf5617c96d7acd"
        cls.record = decision._read(cls.path,cls.pin)
        cls.facts = cls.record["facts"]
        registry = {k:dict(tests=v,criterion="| fixture | frozen | case |",
                          source=dict(requirement=["fixture","case"]))
                    for k,v in cls.record["registered"]["groups"].items()}
        cls.report = dict(binding=cls.record["binding"],review_sha256=cls.record["prior"],
                          items={k:dict(status="PENDING",kind="package" if k.startswith("P") else "requirement")
                                 for k in registry},
                          criteria=dict(packages={k:v for k,v in registry.items() if k.startswith("P")},
                                        requirements={k:v for k,v in registry.items() if not k.startswith("P")}))

    def test_actual_module_and_pending_requirement(self):
        data = self.record
        module,axioms = theorem_replay.selected(data)
        self.assertEqual(decision.digest(module),theorem_replay.MODULE)
        self.assertEqual(len(axioms),43)
        receipt = decision._read(self.path.with_name("lean-replay.json"),
                                 "87fcdfe83ef8872277f9d9465c381bf3204dc2481d5347969e86452138bf17a7")
        self.assertEqual(receipt["record"],self.pin)
        self.assertEqual(receipt["module"],theorem_replay.MODULE)
        self.assertEqual(receipt["axioms"],axioms)
        self.assertEqual((receipt["status"],receipt["implementation"]),("kernel_checked","open"))
        self.assertEqual(data["registered"]["result"]["ran"],42)
        template = dict(binding=self.report["binding"],items={k:dict(status="PENDING",reason="")
                                                               for k in self.report["items"]})
        rows = criteria_review.populate(review,template,self.report,self.path,self.pin)["items"]
        self.assertEqual([k for k,r in rows.items() if r["status"]!="PASSED"],["R22"])
        self.assertIn("Mathlib",rows["R22"]["reason"])
        self.assertFalse(template["items"]["R22"]["reason"])

    def test_never_launch_modified_lean_source(self):
        data = deepcopy(self.record)
        proof = data["facts"]["proof"]
        proof["appendix"] += "\n-- modified\n"
        proof["digest"] = decision.digest((proof["source"]+proof["appendix"]).encode())
        with patch.object(candidate,"checkout",side_effect=AssertionError("started compiler")), \
             self.assertRaisesRegex(ValueError,"approved Lean module"):
            theorem_replay.replay(data)

    def test_dependency_audit(self):
        expected = self.facts["proof"]["axioms"]
        lines = ["ORPROOF_AXIOMS "+k+" "+",".join(v) for k,v in expected.items()]
        self.assertEqual(theorem_replay.read_audits("\n".join(lines),expected),expected)
        for invalid in (lines[:-1],lines+[lines[0]],lines+["ORPROOF_FORBIDDEN hidden"],
                        lines[1:]+["ORPROOF_AXIOMS checkedLoop sorryAx"]):
            with self.assertRaises(ValueError):
                theorem_replay.read_audits("\n".join(invalid),expected)

    def test_rebuild_costs_and_reject_missing_tie(self):
        self.assertEqual(review.best_cost([2,2,2]),4)
        self.assertEqual(len(review.schedules([2,2,2])),4)
        self.assertEqual(len(review.schedules([0]*3)),8)
        self.assertEqual(review.schedules([]),[[[],[],0]])
        facts = deepcopy(self.facts)
        facts["proof"]["samples"][2][2].pop()
        with self.assertRaisesRegex(ValueError,"allowed action coverage"):
            review.assess(facts)

    def test_independent_combination_and_evidence_scope(self):
        for path,value in (
            (("proof","upper","rat",0),3),
            (("proof","axioms","classFloor"),["sorryAx"]),
            (("proof","graph","nodes",1,"id"),"0"*64),
            (("proof","denials","path",0),"accepted"),
            (("graph","replacement",2),"proved"),
            (("graph","timeout",2),"proved"),
            (("paths","changed",0),False),
            (("paths","cold",0),False),
            (("five","bounds",2,"lower"),7),
            (("linear","certificate","bounds","small","multipliers","work"),0),
            (("linear","certificate","bounds","largeRight","branch","rows",0,"origin"),{}),
            (("linear","changes","goals",0,"goals",1,"status"),"proved"),
            (("linear","witness",4),[0,1,1]),
            (("linear","abstract",3),True),
        ):
            bad = deepcopy(self.facts)
            current = bad
            for key in path[:-1]:
                current = current[key]
            current[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                review.assess(bad)
