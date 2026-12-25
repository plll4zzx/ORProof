"""M4.16 G1–G3. Real kernel, solver, execution traces and rejected mutations."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from core.math import load
from orproof.driver import ROOT, study


class Dynamic(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        base = ROOT/"examples/p7/audit"
        self.raw = (base/"complement.json").read_bytes()
        self.dispatch = (base/"dispatch.orp").read_text()
        self.levels = (base/"levels.orp").read_text()

    def test_recursive_dispatch_and_replay(self):
        first = self.out/"first"
        r = study(self.raw,self.dispatch,first,request_limit=2)
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual(r["visits"],[0,0,1])
        self.assertEqual([e["parameters"] for e in r["children"]],[[7],[8]])
        self.assertEqual(r["objective"],20)
        self.assertIn("host_bindings",r["axioms"])
        self.assertEqual(load(first/"cost.json")["calls"]["solver"],2)
        (first/"specialized.json").write_text("{}")
        bad = study(self.raw,self.dispatch,self.out/"tampered",receipt=first,request_limit=2)
        self.assertEqual(bad["issue"]["stage"],"replay")
        self.assertNotIn("point",bad)

    def test_exhausted_budget(self):
        r = study(self.raw,self.dispatch,self.out/"short",request_limit=1)
        self.assertEqual(r["issue"]["classification"],"budget")
        self.assertEqual(r["visits"],[0,0])
        self.assertEqual(len(r["children"]),1)
        self.assertNotIn("point",r)

    def test_skipped_site(self):
        src = """program v1
algorithm Skip() implements host
  if false
    solve integer(bad)
      minimize(1)
      eq(0, 1)
  recover quantity = 8
"""
        with patch("orproof.integer.exchange",side_effect=AssertionError):
            r = study(self.raw,src,self.out/"skip",request_limit=0)
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual(r["children"],[])

    def test_distinct_sites_same_arguments(self):
        src = """program v1
algorithm Bounds() implements host
  state total = 0 - 0
  let cap = 4
  if true
    solve integer(a)
      maximize(1)
      le(1, cap)
    solve integer(b)
      minimize(1)
      ge(1, cap)
    update total = a + b
  recover quantity = total
"""
        r = study(self.raw,src,self.out/"sites")
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual([e["request"]["site"] for e in r["children"]],[0,1])
        self.assertEqual(r["point"],{"quantity":8})

    def test_collection_failures(self):
        for i,body in enumerate(("stack s(1, 0)\n  pop x = s",
                                 "stack s(1, 0)\n  push s = 3\n  push s = 4",
                                 "map m(1, 0)\n  put m[0] = 0\n  erase m[0]\n  fetch x = m[0]",
                                 "set s(2)\n  insert s[2]",
                                 "set s(2)\n  insert s[1]\n  erase s[1]\n  assert has(s, 1)")):
            with self.subTest(body=body):
                src = "program v1\nalgorithm Bad() implements host\n  "+body+"\n  recover quantity = 8\n"
                r = study(self.raw,src,self.out/str(i),action="run")
                self.assertEqual(r["status"],"open")
                self.assertEqual(r["issue"]["stage"],"before",r["issue"])
                self.assertNotIn("output",r)

    def test_three_levels_one_request(self):
        r = study(self.raw,self.levels,self.out/"link")
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual(r["visits"],[0])
        self.assertEqual(r["children"][0]["parameters"],[8])
        self.assertEqual(len(r["children"][0]["request"]["parents"]),2)
        self.assertEqual(r["point"],{"quantity":8})
        for j in range(3):
            for name in ("lift","project"):
                self.assertIn(f"host_{name}{j}",r["axioms"])

    def test_cancelled_offsets_and_projection(self):
        for name,src in (("offsets",self.levels.replace("offset(36)","offset(37)")),
                         ("projection",self.levels.replace("12 - a, 0","11 - a, 0"))):
            with self.subTest(name=name):
                r = study(self.raw,src,self.out/name)
                self.assertEqual(r["children"][0]["audit"],"accepted")
                self.assertEqual(r["issue"]["stage"],"lean")
                self.assertEqual(r["status"],"open")
                self.assertNotIn("objective",r)

    def test_incomplete_chain(self):
        for i,src in enumerate((self.levels.replace("12 - d, 0","12 - d"),
                                self.levels.replace("    project(12 - b - c)\n",""),
                                self.levels.replace("solve integer","model integer"),
                                self.levels.replace("  solve integer","  let other = 2\n  solve integer"))):
            r = study(self.raw,src,self.out/str(i),action="check")
            self.assertEqual(r["issue"]["stage"],"parse")

    def test_dynamic_vectors(self):
        src = """program v1
algorithm Pair() implements host
  state i = 0
  state answer = -1
  while i < 2 invariant i <= 2 decreases 2 - i
    solve integer(x, y)
      maximize(1, 0)
      eq(1, 1, 7 + i)
      ge(0, 1, 0)
    update i = i + 1, answer = x + y
  recover quantity = answer
"""
        r = study(self.raw,src,self.out/"pair")
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual([c["reply"]["certificate"]["point"] for c in r["children"]],[[7,0],[8,0]])

    def test_assertion_is_not_a_solver_guard(self):
        src = self.dispatch.replace("  return next","  assert false\n  return next")
        r = study(self.raw,src,self.out/"assert")
        self.assertEqual(r["issue"]["diagnostic"]["code"],"E_ASSERT")
        self.assertEqual(r["issue"]["classification"],"execution")
        self.assertEqual(len(r["children"]),1)
        self.assertNotIn("point",r)
