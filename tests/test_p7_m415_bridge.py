"""Differential and kernel controls for the experimental ORProof language profile."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from tests.p7 import m415_audit as audit, m415_bridge as bridge
from tests.p7.m415_language import Profile
from core.math import Diagnostic, load


class Bridge(unittest.TestCase):
    def setUp(self):
        self.base = bridge.ROOT/"examples/p7/audit"
        self.source = (self.base/"dynamic.orp").read_text(encoding="utf8")
        self.task = (self.base/"residual.json").read_bytes()
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.out = Path(work.name)

    def test_nested_calls_and_child_bounds(self):
        r = bridge.study(self.task,self.source,self.out/"positive")
        self.assertEqual(r["status"],"instance_checked",r)
        self.assertEqual(r["point"],{"x":3,"y":6})
        for goal in ("beforeRun","afterRun","children","correspondence","original","lemma3"):
            self.assertIn("host_"+goal,r["axioms"])
        for v in r["versions"].values():
            self.assertEqual(v["exit"]["checked_points"],0)
        self.assertNotEqual(r["versions"]["before"]["program"],r["versions"]["after"]["program"])
        self.assertEqual(r["native_refinement"],"open")

    def test_large_signed_interval_inside_loop(self):
        src = """program v1
algorithm Multi() implements host
  state k = 0
  state q = -1
  while k < 2 invariant k <= 2 decreases 2 - k
    solve high = minimize(-1000000000, 7 + k, -2)
    solve tie = maximize(high, 1000000000, 0)
    update q = tie, k = k + 1
  recover quantity = q
"""
        r = bridge.study((self.base/"complement.json").read_bytes(),src,self.out/"large")
        self.assertEqual(r["status"],"instance_checked",r)
        self.assertEqual(r["objective"],20)
        calls = load(self.out/"large/before.json")["cost"]["calls"]
        self.assertEqual(calls["IntervalMin"],4)

    def test_reordered_decisions(self):
        r = bridge.study(self.task.replace(b'"x"',b'"z"'),self.source.replace("recover x","recover z"),
                         self.out/"order")
        self.assertEqual(r["status"],"instance_checked",r)
        self.assertEqual(r["point"],{"z":3,"y":6})

    def test_maximize_and_corrupted_translation(self):
        src = (self.base/"shift.orp").read_text(encoding="utf8")
        run = self.out/"max"
        r = bridge.study((self.base/"complement.json").read_bytes(),src,run)
        self.assertEqual(r["status"],"instance_checked",r)
        self.assertEqual(r["point"],{"quantity":8})
        code = (run/"Replay.lean").read_text(encoding="utf8")
        for old,new in (("def afterIR : Program := ⟨[],","def afterIR : Program := ⟨[[1]],"),
                        (r'\"answer\":[[8]]',r'\"answer\":[[7]]')):
            self.assertIn(old,code)
            status,_,_ = bridge.kernel.audited_module(bridge.kernel.ROOT,code.replace(old,new,1),list(r["axioms"]))
            self.assertNotEqual(status,"accepted")

    def test_feasible_but_suboptimal_recovery(self):
        src = self.source.replace("y = second","y = second + 1")
        r = bridge.study(self.task,src,self.out/"wrong")
        self.assertEqual(r["versions"]["before"]["exit"]["conclusion"],"feasible")
        self.assertEqual(r["issue"]["stage"],"lean")
        self.assertNotIn("point",r)

    def test_budgets_ranks_contracts(self):
        for old,new,depth,code,line in (
            ("Count(3)","Count(3)",2,"E_BUDGET",14),
            ("Count(k - 1)","Count(k)",8,"E_RANK",11),
            ("decreases units - i","decreases units",8,"E_RANK",22),
            ("31, 1)","1, 1)",8,"E_PRE",30)):
            with self.subTest(code=code,line=line):
                r = bridge.study(self.task,self.source.replace(old,new),self.out/str(line),depth)
                self.assertEqual(r["issue"]["diagnostic"]["code"],code)
                self.assertEqual(r["issue"]["source"]["line"],line)
                self.assertNotIn("audit",r)

    def test_standalone_and_false_lemma(self):
        r = bridge.study(None,self.source,self.out/"lemma")
        self.assertEqual(r["status"],"lemmas_checked",r)
        self.assertNotIn("original",r["axioms"])
        self.assertEqual(r["declarations"][3]["use"]["index"],2)
        bad = self.source.replace("<= y + 1","< y")
        r = bridge.study(None,bad,self.out/"bad")
        self.assertEqual(r["status"],"open")
        self.assertEqual(r["issue"]["lemma"],"spare")
        self.assertEqual(r["issue"]["source"]["line"],6)

    def test_reject_unbound_and_malformed_declarations(self):
        for old,new in (("using residual","using missing"),("predicate meets","predicate remaining"),
                        ("demand - used","demand - unknown"),("demand - used","demand < used"),
                        ("remaining(demand, first)","remaining(demand)"),
                        ("minimize(minimum, 31, 2)","minimize(minimum, 31)")):
            with self.subTest(new=new), self.assertRaises(Diagnostic):
                Profile(self.source.replace(old,new)).compile()

    def test_native_recursion_loop_and_limit(self):
        source = (self.base/"recursive.orp").read_text(encoding="utf8")
        fixture = load(self.base/"memory.json")
        r = audit.probe(source,fixture,self.out)
        self.assertEqual(r["status"],"trace_checked",r)
        self.assertEqual(r["moves"],[1,3,2,0])
        # This extra call is unused but must execute and cannot silently truncate.
        deep = source.replace("call offset","call extra = Count(9)\n      call offset")
        dst = self.out/"limit"
        dst.mkdir()
        r = audit.probe(deep,fixture,dst)
        self.assertEqual(r["issue"]["classification"],"budget",r)
        self.assertEqual(r["issue"]["stage"],"native_execution")
