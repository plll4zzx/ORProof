"""Keep synthesis, trace replay, logical transport and real objective checks distinct."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import m413 as search, m413_infer as infer, m413_integer as integer
from tests.p7.m411_study import coupled, m4_challenge
from tests.p7.m412_native import Native, execute, reference
from tests.test_p7_implied_box import MODEL, PROOF


class FoldTests(TestCase):
    @classmethod
    def setUpClass(cls):
        m4_challenge.build()
        cls.model = coupled(12)
        cls.plan = dict(lanes=2,nested=True,offset=1,score="positive")

    def test_fold_shapes_and_odd_tail(self):
        for nested,lanes,score,offset in product((False,True),(1,2,4),("positive",1,0),(1,2)):
            with self.subTest(shape=(nested,lanes,score,offset)):
                p = search.program(dict(nested=nested,lanes=lanes,score=score,offset=offset))
                engine = Native(p)
                r = execute(self.model,engine)
                self.assertEqual(len(reference(engine,r)),5)
                self.assertEqual(r["history"][-1]["cost"],99)

    def test_rank_reset_and_non_decrease(self):
        code = search.program(self.plan)
        for exp in ("loaded - column","n - i"):
            engine = Native(code.replace("decreases "+exp,"decreases 1"))
            session = engine.session(3)
            session.send(None)
            if exp == "n - i":
                self.assertEqual(session.send(dict(hits=[1,0,0],gaps=[1,0,0],costs=[0]*3)),2)
            with self.assertRaisesRegex(ValueError,"native exit -5"):
                session.send(dict(hits=[0]*3,gaps=[0]*3,costs=[0]*3))
        with self.assertRaisesRegex(ValueError,"native exit -2"):
            bad = Native(code.replace("hits[i]","hits[i + 1]")).session(1)
            bad.send(None)
            bad.send(dict(hits=[0],gaps=[0],costs=[0]))

    def test_induction_must_support_exit(self):
        for score in ("positive",1):
            plan = dict(self.plan,score=score)
            result = infer.discover(plan)
            self.assertTrue(result["rejected"])
            for clauses in (result["clauses"],[]):
                source,names = infer.emit(plan,clauses)
                status,_,log = kernel.audited_module(kernel.ROOT,"import ORProof.Audit\n"+source,names)
                self.assertEqual(status=="accepted",bool(clauses),log[:300])
                if not clauses:
                    self.assertIn("exitFold",log)

    def test_deleting_a_row_loses_transfer(self):
        algorithm = search.program(self.plan)
        engine = Native(algorithm)
        for drop in (False,True):
            task = search.regroup(self.model,2)
            if drop:
                task["scenarios"][0]["rows"].pop()
            run = execute(task,engine)
            calls = reference(engine,run)
            point = run["history"][-1]["point"]
            src,names = search.lab.generate(task,1,"positive",run["history"],calls,algorithm=algorithm)
            extra,labels = search.transfer(self.model,1,point)
            status,_,log = kernel.audited_module(kernel.ROOT,src+extra,names+labels)
            self.assertEqual(status=="accepted",not drop,log[:300])
            if drop:
                self.assertIn("sameSafety",log)
        with self.assertRaisesRegex(ValueError,"universal"):
            search.regroup(dict(self.model,quantifier="expected"),2)

    def test_paired_directions_and_wrong_cost(self):
        model = integer.sf.reify(integer.sf.compile_task(MODEL,PROOF))
        path = integer.descend(model,[integer.sf.RADIX,1,0])
        self.assertEqual(path["value"],-7)
        with self.assertRaisesRegex(ValueError,"feasible"):
            integer.descend(model,[integer.sf.RADIX,0,0])
        cert = integer.bounds.dual(model)
        with TemporaryDirectory() as d:
            for delta in (0,1):
                report = integer.bounds.sparse(MODEL,PROOF,cert,Path(d),
                                               witness=dict(path,value=path["value"]+delta))
                self.assertEqual(report["status"]=="accepted",delta==0)
                if delta:
                    self.assertIn("improvedCost",(Path(d)/"audit.log").read_text())
