"""Candidate evidence must remain distinct from milestone acceptance."""
from copy import deepcopy
from unittest import TestCase, skip

from checks import m1
from core.math import identity, load

from formal import kernel


class Review(TestCase):
    def test_transitive_axiom_policy(self):
        kernel.build(kernel.ROOT)
        for code, outcome, deps in (
                ("theorem exampleProof : True := True.intro", "accepted", []),
                ("axiom unofficial : True\ntheorem exampleProof : True := unofficial",
                 "forbidden_axiom", ["unofficial"])):
            source = ("import ORProof.Audit\n"+code+"\ntheorem probe : True := exampleProof\n"
                      "run_cmd ORProof.audit `probe\n")
            status, axioms, log = kernel.check_module(kernel.ROOT,source,["probe"])
            self.assertEqual(status,outcome,log[:300])
            self.assertEqual(axioms["probe"],deps)

    def setUp(self):
        self.plan = load(m1.ROOT/m1.REGISTRY)
        self.docs = [(m1.ROOT/"docs"/(k+".md")).read_text(encoding="utf8")
                     for k in ("implementation-plan","development-status","requirements")]
        self.names = m1.validate(self.plan,*self.docs)
        self.version = {"baseline":"current","inventory":"same","docs":"same"}

    def test_coverage_and_criteria_are_bound(self):
        self.assertEqual(len(self.names),69)
        self.assertEqual(len(m1.select(self.names,"linux")),9)
        for index,old,new in ((0,"从原输入重建预期命题","核验摘要"),(1,"| R08、R21、R22、Q01 |","| R08 |"),
                              (1,"[test_domain_and_cost]","[test_other]"),(1,"| S01 |","| S02 |"),
                              (2,"| S07 |","| S99 |")):
            docs = list(self.docs)
            self.assertIn(old,docs[index])
            docs[index] = docs[index].replace(old,new)
            with self.subTest(old=old), self.assertRaises(m1.trace.Invalid):
                m1.validate(self.plan,*docs)
        plan = deepcopy(self.plan)
        next(iter(plan["layers"].values()))["negative"] = []
        with self.assertRaises(m1.trace.Invalid):
            m1.validate(plan,*self.docs)

    def sample(self, suite):
        observed = dict.fromkeys(m1.select(self.names,suite),"passed")
        return dict(schema=m1.RUN, suite=suite, version=self.version, status="observed",
                    acceptance="open", ran=len(observed), incidents=[], tests=observed,
                    runtime=dict(system="Linux",machine="x86_64",python="example"))

    def merge(self, a, b):
        return m1.combine(self.version,self.plan,self.names,
                          {"portable":(a,identity(m1.RUN,a)), "linux":(b,identity(m1.RUN,b))})

    def test_wrong_version_missing_and_forged_success(self):
        a = self.sample("portable")
        b = self.sample("linux")
        index = self.merge(a,b)
        self.assertEqual(index["acceptance"],"open")
        self.assertEqual(len(index["safety"]),17)
        self.assertEqual(len(index["applicability_review"]),35)
        self.assertTrue(all(row["score"] is None for row in index["layers"].values()))
        for change in (dict(version=dict(self.version,inventory="other")), dict(tests={}),
                       dict(suite="linux"), dict(ran=1), dict(acceptance="passed"), dict(incidents=["error"])):
            with self.assertRaises(m1.trace.Invalid):
                self.merge(dict(a,**change),b)
        digest = identity(m1.RUN,b)
        name = self.plan["safety"]["S18"][0]
        b["tests"][name] = "skipped"
        with self.assertRaisesRegex(m1.trace.Invalid,"receipt digest"):
            m1.check_run(self.version,self.names,"linux",b,digest)
        with self.assertRaises(m1.trace.Invalid):
            self.merge(a,b)
        b["status"] = "failed"
        result = self.merge(a,b)
        self.assertEqual(result["status"],"failed")
        self.assertEqual(result["safety"]["S18"]["missing"],[name])

    def test_observations_fail_closed(self):
        class Outcomes(TestCase):
            def example(self):
                with self.subTest(case=1):
                    self.fail("marker")
            @skip("unavailable")
            def unavailable(self):
                pass
            def timeout(self):
                raise TimeoutError()
        cases = [Outcomes(k) for k in ("example","unavailable","timeout")]
        result = m1.Observations([case.id() for case in cases]+["absent"])
        for case in cases:
            case.run(result)
        self.assertEqual(list(result.observed.values()),["failed","skipped","error","not_run"])
        self.assertEqual(m1.status(result.observed,result.incidents),"failed")
        self.assertNotIn("marker",str(result.observed))
