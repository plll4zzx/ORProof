"""Challenge universal typed execution separately from loop invariants and example runs."""
from unittest import TestCase

from core.program import explore, run
from formal import kernel
from tests.test_vector_fold import PACK, SCAN, SELECT, VALUES, compile_task


class RefinementTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT,"build","ORProof.StackRefinement","ORProof.Expected").check_returncode()

    def check(self, g, *, reject=False):
        code,names,_ = g.generate()
        status,axs,log = kernel.audited_module(kernel.ROOT,code,names)
        if reject:
            self.assertEqual(status,"open",log[:300])
            self.assertIn("omega could not prove",log)
            self.assertNotIn("ORPROOF_INPUT",log)
            self.assertNotIn("sorryAx",axs["host_familyBound"])
            self.assertIn("sorryAx",axs["host_atHead"])
            self.assertIn("sorryAx",axs["host_stackFamily"])
            return
        self.assertEqual(status,"accepted",log[:460])
        for key in ("host_atHead","host_stackFamily","host_stackGuarantee",
                    "ORProof.StackRefinement.unroll","ORProof.StackRefinement.transfer"):
            self.assertIn(key,axs)

    def test_same_samples_but_a_different_typed_guard(self):
        # Independent fault between lifting and decoding. Both procedures remain feasible.
        g,p,t,cases = compile_task(SCAN,PACK)
        other,q,_,_ = compile_task(SCAN.replace("if used","if n < 6 and used"),PACK)
        for case in cases:
            a,b = (run(program,t,case) for program in (p,q))
            self.assertEqual((a["output"],a["counts"]["steps"]),(b["output"],b["counts"]["steps"]))
        unseen = t.contract.problem.bind(dict(n=6,w=[1]*6,v=[1]*6,capacity=4))
        self.assertNotEqual(run(p,t,unseen)["output"],run(q,t,unseen)["output"])
        # Both host and proposed machine receive the changed key. No concrete trial is supplied.
        g.proc = other.proc
        self.check(g,reject=True)

    def test_extra_check_changes_steps_without_changing_answers(self):
        g,p,t,cases = compile_task(SCAN,PACK)
        other,q,_,_ = compile_task(SCAN.replace("  return","  assert 0 <= i\n  return"),PACK)
        for case in cases:
            x,y = (run(program,t,case) for program in (p,q))
            self.assertEqual(x["output"],y["output"])
            self.assertEqual(x["counts"]["steps"]+1,y["counts"]["steps"])
        g.proc = other.proc
        self.check(g,reject=True)

    def test_fallback_updates_the_register(self):
        src = SELECT.replace("where (take == 1 and 0 <= gain[i]) or (take == 0 and gain[i] <= 0) prefer take",
                             "where take == 1 and 0 < gain[i] prefer take\n    else\n      update take = 0")
        g,p,t,_ = compile_task(src,VALUES)
        self.check(g)
        for values in ([1,-1,0],[0,2,-1],[-2,3,1]):
            case = t.contract.problem.bind(dict(n=len(values),gain=values))
            result = run(p,t,case)
            self.assertEqual(result["status"],"execution_checked")
            self.assertEqual(result["output"]["point"]["x"],[int(v>0) for v in values])
            self.assertEqual(result["counts"]["steps"],5+3*len(values)+sum(v<=0 for v in values))

    def test_price_changes_preference_with_coincident_results(self):
        src = SELECT.replace("(take == 1 and 0 <= gain[i]) or (take == 0 and gain[i] <= 0) prefer take",
                             "i < n prefer gain[i] * take").replace("plan[i] = take","plan[i] = 0")
        g,p,t,_ = compile_task(src,dict(VALUES,contract=PACK["contract"]))
        self.check(g)
        case = t.contract.problem.bind(dict(n=3,gain=[-2,0,3]))
        self.assertEqual(run(p,t,case)["actions"],[1,0,0])
        tree = explore(p,t,case)
        self.assertEqual(tree["coverage"],"complete")
        self.assertEqual(len(tree["executions"]),8)
        for e in tree["executions"]:
            self.assertEqual(e["output"]["point"]["x"],[0,0,0])
            self.assertEqual(e["counts"]["steps"],14)
