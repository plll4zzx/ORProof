"""Request, prefix, proof and source-search checks for the development protocol."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from formal import kernel
from tests.p7 import m411, m411_search as search, m411_study as study


class Sessions(TestCase):
    @classmethod
    def setUpClass(cls):
        study.m4_challenge.build()
        kernel.lake(kernel.ROOT,"build","ORProof.SymbolicMap").check_returncode()
        cls.model = study.coupled(12)
        cls.policy = m411.ctl.compile_policy(m411.SESSION.read_text())
        cls.history, cls.calls = m411.execute(cls.model, cls.policy)

    def audit(self, *, accepted=False, **changes):
        args = dict(model=self.model, ratio=1, tree=1, history=self.history, calls=self.calls)
        code,names = m411.generate(**dict(args, **changes))
        status, _, log = kernel.audited_module(kernel.ROOT,code,names)
        if accepted:
            self.assertEqual(status,"accepted",log[:500])
            self.assertIn("familyRun", names)
            self.assertIn("ORProof.Feedback.launch", names)
        else:
            self.assertNotEqual(status,"accepted")
            self.assertTrue("proved that the proposition" in log or "unsolved goals" in log,log[:500])

    def test_original_and_all_prefixes(self):
        self.assertEqual([c["move"] for c in self.calls],[1,2,3,4,0])
        self.assertEqual([c["data"]["n"] for c in self.calls],[0,3,6,9,12])
        self.assertEqual(self.history[-1]["cost"],99)
        self.audit(accepted=True)

    def test_control_and_stale_feedback(self):
        stale = deepcopy(self.calls)
        stale[-1]["data"]["costs"][0] += 1
        self.audit(calls=stale)
        changed = search.program(1).replace("return move = selected","return move = 0")
        self.audit(algorithm=changed)
        stale = deepcopy(self.history)
        stale[2]["active"].reverse()
        with self.assertRaisesRegex(ValueError,"revision|active"):
            m411.generate(self.model,1,1,stale,self.calls)

    def test_failed_premise_then_learn(self):
        self.assertEqual(search.learn(0)["used"],[])
        self.assertEqual(search.learn(2)["used"],[1])
        self.assertEqual(search.learn(1)["used"],[0,1])
        self.audit(used=[0])

    def test_bad_request_or_timeout(self):
        with self.assertRaisesRegex(ValueError, "deadline"):
            m411.execute(self.model,self.policy,budget_ms=0)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            m411.port(self.model,self.model["scenarios"],2,500)
        with self.assertRaisesRegex(ValueError, "invalid request"):
            m411.port(self.model,None,2,500)
        with patch.object(m411.backends,"solve",side_effect=AssertionError):
            h,c = m411.execute(dict(self.model, scenarios=[
                dict(name="s",rows=[dict(rule="r", coefficients=[1]*12, sense="le", rhs=1)])]),
                self.policy)
            self.assertEqual([r["move"] for r in c],[1,0])

    def test_learned_branch_changes_research(self):
        model = deepcopy(self.model)
        s = model["scenarios"][2]
        s["rows"].append(dict(s["rows"][0],rule="d2",rhs=1))
        tree = (1,1,3)
        policy = m411.ctl.compile_policy(search.program(tree))
        history, calls = m411.execute(model,policy)
        self.assertEqual(calls[1]["move"],4)
        self.assertEqual(history[-1]["cost"],99)
        self.audit(model=model,tree=tree,history=history,calls=calls,accepted=True)
        self.audit(model=model,tree=1,history=history,calls=calls)
