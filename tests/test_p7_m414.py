"""No learned decision, guessed theorem or external solution authorizes a claim."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import m414_control as control, m414_mixed as mixed, m414_select as select
from tests.p7 import m414_study as study, m411_search, m413_infer

MIXED = b"""NAME mixed
ROWS
 N obj
 G floor
 E target
COLUMNS
 M1 'MARKER' 'INTORG'
 x obj 1 floor 1
 x target 1
 M2 'MARKER' 'INTEND'
 y obj 1 floor 1
 y target 2
RHS
 b floor 1 target 2
BOUNDS
 UP box x 1
 UP box y 1
ENDATA
"""


class ApplicabilityTests(TestCase):
    @classmethod
    def setUpClass(cls):
        study.prior.m4_challenge.build()
        cls.plan = dict(nested=True,offset=1,lanes=1,cap=1,
                        score=["bands",control.grow([0,0,1,7,19],[0,4,8])])

    def test_learning_uses_outcomes_only_during_training(self):
        actions = ["adopt","modify","abandon"]
        records = [dict(features=dict(hits=i),
                        trials={a:dict(rows=1 if a==best else 8,calls=1,steps=9) for a in actions})
                   for i,best in enumerate(actions) for _ in range(3)]
        policy = select.learn(records,actions)
        for i,best in enumerate(actions):
            self.assertEqual(select.choose(policy,dict(hits=i))["action"],best)
        records[0]["trials"]["adopt"] = dict(error="unavailable")
        self.assertNotEqual(select.learn(records[:3],actions)["action"],"adopt")
        self.assertEqual(select.choose(policy,dict(hits=0))["action"],"adopt")

    def test_predictions_do_not_erase_failures(self):
        decision = dict(action="adopt")
        row = dict(status="accepted",calls=2,rows=8,cost=3)
        records = dict(adopt=row,abandon=dict(row,calls=1))
        self.assertEqual(study.summarize(decision,records)["regret"],1)
        records["adopt"] = dict(row,cost=4)
        self.assertEqual(study.summarize(decision,records)["status"],"different_costs")
        records["adopt"] = dict(status="open")
        self.assertEqual(study.summarize(decision,records)["status"],"unresolved")

    def test_new_branch_structure_and_first_maximum(self):
        source = study.fold.program(self.plan)
        self.assertEqual(source.count("if gaps[i] <="),3)
        engine = study.native.Native(source)
        for gaps in ([0,5,6,8],[1,7,9,72],[9,9,0,0],[0,0,0,0]):
            frame = dict(n=4,hits=[int(v>0) for v in gaps],gaps=gaps,costs=[1]*4)
            state = engine.session(4)
            moves = [state.send(None),state.send(frame)]
            scores = [sum(x>cut for cut in (0,4,8)) for x in gaps]
            self.assertEqual(moves[-1],scores.index(max(scores))+2 if any(scores) else 0)
            study.native.reference(engine,dict(frames=[frame],moves=moves))

    def test_guessed_suffix_bound_and_counterexample(self):
        plan = self.plan
        guard = control.discover(plan["score"][1])
        self.assertEqual(guard["stop"],3)
        self.assertTrue(guard["counterexamples"])
        tree = plan["score"]
        source = "import ORProof.Gap\nopen ORProof Semantics\n"
        source += (study.lab.ctl.ROOT/"library/p7/Feedback.lean").read_text()
        source += m411_search.family(tree,m411_search.learn(tree)["used"])
        extra,names = m413_infer.emit(plan,m413_infer.discover(plan)["clauses"])
        for text,ok in [(extra,True),(extra.replace("score h g ≤ 3","score h g ≤ 2"),False)]:
            status,_,log = kernel.audited_module(kernel.ROOT,source+text,names)
            self.assertEqual(status=="accepted",ok,log[:450])
            self.assertIn("skipExactly",log)

    def test_fractional_continuous_column_and_wrong_integrality(self):
        claim = dict(lower=1,trace=[dict(point=[2,1],den=2,cost=3)])
        stricter = MIXED.replace(b" M2 'MARKER' 'INTEND'\n",b"").replace(
            b"RHS\n",b" M2 'MARKER' 'INTEND'\nRHS\n")
        with TemporaryDirectory() as d:
            for raw,guess,ok in ((MIXED,claim,True),(stricter,claim,False),
                                  (MIXED,dict(claim,lower=2),False),
                                  (MIXED,dict(claim,trace=[dict(point=[2,1],den=2,cost=2)]),False)):
                result = mixed.certify(raw,guess,Path(d))
                self.assertEqual(result["status"]=="accepted",ok)

    def test_diagnostic_counts_ties_and_exposes_largest_miss(self):
        from tests.p7.m414_diagnosis import diagnose
        row = dict(decision=dict(action="adopt"))
        a = dict(calls=1,rows=3,cost=10)
        b = dict(a,rows=6)
        result = diagnose([row]*4,[dict(adopt=a,abandon=a),dict(adopt=b,abandon=a),
                                    dict(adopt=a,abandon=dict(error="timeout")),
                                    dict(adopt=a,abandon=dict(b,cost=12))])
        self.assertEqual(result["totals"]["tied"],1)
        self.assertEqual(result["failures"],[2,3])
        self.assertEqual(result["worst"],dict(index=1,chosen="adopt",best="abandon",regret=3))
