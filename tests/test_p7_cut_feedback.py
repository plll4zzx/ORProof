"""Real Lean failures, transitive use, source paths and cold comparisons."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from core.math import load
from orproof import diagnosis,cut_modules
from orproof.driver import ROOT,study
from orproof.research import algorithm
from tests.test_p7_research_api import ranks,reference


def annotated(strong):
    candidate = ranks(algorithm(reference()["candidate"]))
    files = candidate["files"]
    contract = """  requires 0 <= slots and 0 <= room
  ensures result <= slots
  ensures 2 * result <= room
  ensures room < 2 * result + 2 or result == slots
  decreases slots"""
    src = files["batches.orp"].replace("  decreases slots",contract)
    outer,inner = "invariant 0 <= count","invariant 0 <= used"
    if strong:
        outer += " invariant count <= 7 invariant used <= capacity invariant used == 2 * count"
        inner += " invariant used <= target invariant target <= capacity invariant target == 2 * (count + batch)"
        inner += " invariant 1 <= batch invariant count + batch <= 7"
    for rank,claims in (("7 - count",outer),("target - used",inner)):
        suffix = " decreases "+rank
        src = src.replace(suffix," "+claims+suffix)
    files["batches.orp"] = src
    return files


class Feedback(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        ex = ROOT/"examples"
        data = self.work/"instance.json"
        data.write_text('{"capacity":5}')
        self.standard = (ex/"step_capacity.json",ex/"contracts/family_optimal.json",
                         ex/"analysis/increments.json",[data])

    def check(self,source,name,**kwargs):
        out = self.work/name
        r = study(None,source,out,standard=self.standard,entry=self.work/"batches.orp",limit=100,**kwargs)
        return r,load(out/"feedback.json")

    def test_trace_repair_and_invalidation(self):
        for name,text in annotated(False).items():
            (self.work/name).write_text(text)
        bad,info = self.check(annotated(False)["batches.orp"],"weak")
        self.assertEqual(bad["issue"]["source"]["line"],23)
        self.assertEqual(info["direct"],["cut0"])
        self.assertEqual(info["classification"],"proof_open")
        self.assertEqual(set(info["blocked"]),{"localCuts","familyBound","solverOptimal","executionFamily"})
        self.assertEqual(info["unknown"],[])
        graph = info["proof_graph"]
        self.assertEqual(graph["localCuts"]["blocked_by"],["cut0"])
        self.assertEqual(graph["executionFamily"]["blocked_by"],["familyBound"])
        self.assertEqual(graph["cut3"]["status"],"locally_audited")
        self.assertEqual(info["bindings"]["procedures"][0]["slots"]["v0"],"count")
        cut = next(r for r in info["goals"] if r["kind"]=="cut0")
        self.assertEqual(len(cut["branches"]),2)
        for branch in cut["branches"]:
            self.assertEqual([s["source"]["line"] for s in branch["steps"]],[14,15,16,23])
            self.assertEqual(branch["phase"],"return_postcondition")
            self.assertTrue(branch["target"] and branch["hypotheses"])
        # A saved Lean file is never an input to the next compilation.
        (self.work/"weak/Family.lean").write_text("corrupted")
        r,fresh = self.check(annotated(True)["batches.orp"],"fixed",previous=self.work/"weak")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertTrue(fresh["cold_checked"])
        self.assertEqual(fresh["pending"],[])
        self.assertEqual(set(fresh["work"]["hits"]),{"cut3","cut4","requires3_3"})
        self.assertEqual(fresh["work"]["changed"],[0,1,2])
        for i in range(5):
            key = "cut"+str(i)
            self.assertEqual(graph[key]["key"]==fresh["proof_graph"][key]["key"],i in (3,4))
        self.assertEqual({r["kind"] for r in fresh["goals"] if r["reused"]},set(fresh["work"]["hits"]))

    def test_branch_counterexample(self):
        bad,f = self.check("""program v1
algorithm Trial() implements host
  if capacity < 2
    return x = 0
  return x = 0
""","branch")
        self.assertEqual(bad["status"],"open")
        self.assertEqual(f["classification"],"counterexample")
        self.assertEqual(bad["issue"]["source"]["line"],5)
        self.assertEqual(f["direct"],["cut0"])
        self.assertEqual(f["witnesses"][0]["status"],"counterexample")

    def test_independent_and_dependent_lemmas(self):
        text = """math v1
function twice(n) = 2 * n
lemma bad(n) = n <= twice[n]
lemma dependent(n) = n <= twice[n] using bad(n)
lemma separate(n) = n == n
lemma other(n) = n < n
"""
        out = self.work/"math"
        r = study(None,text,out,action="lemmas")
        f = load(out/"feedback.json")
        self.assertEqual(r["status"],"open")
        self.assertEqual(f["direct"],["math.bad","math.other"])
        self.assertEqual(f["blocked"],["math.dependent"])
        self.assertEqual(f["proof_graph"]["math.separate"]["status"],"locally_audited")
        self.assertEqual(f["proof_graph"]["math.dependent"]["blocked_by"],["math.bad"])

    def test_alternative_return_and_impossible_fallback(self):
        start = """program v1
algorithm Thresholds() implements host
  state extra = 0
  choose extra in range(2) where true prefer extra
"""
        end = "".join(f"  if capacity < {2*i+2}\n    return x = {i}\n" for i in range(7))+"  return x = 7\n"
        bad,f = self.check(start+"  if extra == 1\n    return x = 0\n"+end,"action")
        self.assertEqual(bad["issue"]["source"]["line"],6)
        self.assertEqual(f["classification"],"counterexample")
        self.assertEqual(f["witnesses"][0]["actions"],[1])
        self.assertTrue(bad["issue"]["branches"])
        for branch in bad["issue"]["branches"]:
            self.assertEqual(branch["actions"],[dict(path="/body/1",arm=1)])
            self.assertEqual(branch["phase"],"return_postcondition")
        good,info = self.check(start+end,"both")
        self.assertEqual(good["status"],"family_checked",good.get("issue"))
        self.assertEqual(info["pending"],[])
        self.assertEqual(diagnosis.selection(["right","right"],2,True),2)
        self.assertIsNone(diagnosis.selection(["left","left","right","right"],2,True))
        self.assertIsNone(diagnosis.selection(["unexpected"],2,True))

    def test_disagreeing_audits(self):
        for verdict,axioms in [("open",{}),("accepted",{"cut0":["propext"]})]:
            with self.assertRaisesRegex(ValueError,"disagree"):
                cut_modules.crosscheck(dict(comparison=(verdict,axioms)),"accepted",{"cut0":[]},"")
        claims = dict(work={},comparison=("open",None))
        cut_modules.crosscheck(claims,"open",{},"")
        self.assertEqual(claims["work"]["outcome"],"open")

    def test_unattributed_and_budget(self):
        self.assertEqual(diagnosis.state("child",["parent"],{"parent":{"status":"direct_failure"}},
                                         {},{},False),("unknown",[]))
        self.assertEqual(diagnosis.classify(dict(stage="family",diagnostic=dict(code="E_CAPABILITY")),{}),
                         "unsupported")
        self.assertEqual(diagnosis.classify(dict(stage="lean",classification="budget"),{}),"budget")
        self.assertEqual(diagnosis.classify(dict(stage="replay"),{}),"evidence")
        _,info = self.check(ranks(algorithm(reference()["candidate"]))["files"]["batches.orp"]
                            .replace("import math Batch","function space(n) = 2 * n"),"missing")
        self.assertEqual(info["classification"],"missing_annotation")
