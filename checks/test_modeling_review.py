"""Mutations of real bcee359 receipts and independent model checks."""
from copy import deepcopy
import unittest

from . import criteria_tests, modeling_review as review
from .acceptance import candidate, decision


class ModelingReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = candidate.EVIDENCE/"bcee359"/"modeling.json"
        cls.record = decision._read(cls.path,"6149f1d2a564d0ca367e76914646b5e4ae9d2b14038e02b050fb0f23044d44e9")
        tests = cls.record["registered"]
        cls.registry = {k:dict(tests=v) for k,v in tests["groups"].items()}

    def test_all_packages_and_explicit_gap(self):
        record = self.record
        self.assertEqual(record["source"],review.source())
        self.assertEqual(record["acceptance"],"open")
        self.assertEqual(record["pending"],{"R02":review.DOMAIN_GAP})
        self.assertEqual(set(record["results"]),set(criteria_tests.MODELING)-{"R02"})
        self.assertEqual(review.encode(review.assess(record["facts"])),review.encode(record["results"]))
        self.assertEqual(record["registered"]["result"]["ran"],35)

    def test_cannot_skip_registered_test_or_change_pin(self):
        tests = self.record["registered"]
        binding = self.record["binding"]
        criteria_tests.verify(tests,binding,self.registry,criteria_tests.MODELING)
        for key in ("skip","scope","omission","incident","changed"):
            bad = deepcopy(tests)
            result = bad["result"]
            if key=="skip":
                result["tests"][next(iter(result["tests"]))] = "skipped"
            if key=="scope":
                result["version"]["baseline"] = "0"*64
            if key=="omission":
                bad["groups"]["P1-02"].pop()
            if key=="incident":
                result["incidents"].append("failed")
            if key=="changed":
                result["ran"] = True
            with self.subTest(key=key), self.assertRaises(ValueError):
                criteria_tests.verify(bad,binding,self.registry,criteria_tests.MODELING)

    def test_synchronized_wrong_evaluations(self):
        for i in (0,2,5):
            report = deepcopy(self.record["facts"]["baseline"])
            row = report["cases"][i]["rows"][-1]
            for key in ("expected","actual","independent","adapter"):
                if row[key]:
                    row[key]["objective"] += 1
            with self.subTest(i=i), self.assertRaises(ValueError):
                review.differential(report)
        report = deepcopy(self.record["facts"]["baseline"])
        report["cases"][4]["rows"][0] = report["cases"][4]["rows"][1]
        with self.assertRaises(ValueError):
            review.differential(report)

    def test_missing_obligations_and_inflated_authority(self):
        for path,value in (
            (("terms","alpha",0),1),
            (("contracts","programs",2,0),["/body/6"]),
            (("contracts","preconditions",1),"proved"),
            (("contracts","individual",0),"exit_checked"),
            (("allocation","links","no_deadline","BR03",1),"encoded"),
            (("allocation","reverse","historical_routes@1"),"requires_replay"),
            (("structures","false_optimum",0),"accepted"),
            (("structures","axioms","chainInfimum"),["sorryAx"]),
            (("limits","expected",0),"proved"),
            (("contracts","class_check",1),"class"),
        ):
            facts = deepcopy(self.record["facts"])
            target = facts
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                review.assess(facts)
