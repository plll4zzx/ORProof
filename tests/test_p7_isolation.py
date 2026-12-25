"""Compare the same input with and without recovery of independent Lean branches."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from core.math import load
from orproof import cut_modules
from orproof.driver import ROOT, study, compare_shared
from tests.test_p7_cut_feedback import annotated


BASE = """math v1
function twice(n) = 2 * n
lemma bad(n) = n <= twice[n]
lemma good(n) when 0 <= n = n <= twice[n]
"""
ENTRY = """math v1
import math Shared
lemma dependent(n) = n <= twice[n] using bad(n)
lemma separate(n) when 0 <= n = n <= twice[n] using good(n)
lemma edit(n) = n == n
"""


class Isolation(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)

    def run_case(self,name,source,policy="isolate",**kwargs):
        out = self.folder/name
        report = study(None,source,out,previous=None if name=="parent" else self.folder/"parent",
                       shared_policy=policy,**kwargs)
        return report,load(out/"feedback.json"),load(out/"cost.json")

    def test_same_revision_cost_and_branch(self):
        (self.folder/"Shared.orp").write_text(BASE)
        opts = dict(entry=self.folder/"Trial.orp",action="lemmas")
        self.run_case("parent",ENTRY,**opts)
        (self.folder/"parent/Replay.lean").write_text("invalid")
        source = ENTRY.replace("n == n","n <= n")
        result = compare_shared(None,source,self.folder/"runs",previous=self.folder/"parent",**opts)
        self.assertEqual(result["status"],"open")
        control = None
        for policy,stages in [("cold",["cold"]),("batch",["shared","cold"]),
                              ("isolate",["shared","isolated","root","cold"])]:
            folder = self.folder/"runs"/policy
            r,f,c = (load(folder/(name+".json")) for name in ("report","feedback","cost"))
            self.assertEqual(result["policies"][policy]["modules"],c["modules"])
            self.assertEqual(r["status"],"open")
            self.assertEqual(f["direct"],["math.bad"])
            self.assertEqual(f["blocked"],["math.dependent"])
            identity = (r["parent"],r["revision"],r["module"],r["audit"],r["axioms"],c["budgets"])
            if control is None:
                control = identity
            self.assertEqual(control,identity)
            modules = c["modules"]
            attempts = modules["attempts"]
            self.assertEqual([a["stage"] for a in attempts],stages)
            self.assertEqual(modules["count"],len(stages))
            self.assertEqual(modules["submitted_bytes"],sum(a["submitted_bytes"] for a in attempts))
            self.assertEqual(attempts[-1]["submitted_bytes"],(folder/"Replay.lean").stat().st_size)
            self.assertGreaterEqual(c["elapsed_ns"],sum(a["elapsed_ns"] for a in attempts))
            if policy!="isolate":
                self.assertFalse(f["math_work"].get("hits"))
        work = f["math_work"]
        self.assertEqual(work["hits"],["twice","good","separate"])
        self.assertEqual(work["excluded"],["bad","dependent"])
        self.assertTrue(work["cold_checked"])
        self.assertEqual([a["status"] for a in attempts],["open","accepted","open","open"])
        self.assertEqual(work["parent_bytes"],sum(a["submitted_bytes"] for a in attempts[:2]))
        self.assertNotEqual(work["attempts"][0]["key"],work["shared"])
        self.assertEqual(work["attempts"][1]["key"],work["shared"])
        self.assertEqual([g["name"] for g in f["goals"] if g["reused"]],["good","separate"])

    def test_open_cut_with_independent_sections(self):
        files = annotated(False)
        for name,text in files.items():
            (self.folder/name).write_text(text)
        ex = ROOT/"examples"
        opts = dict(entry=self.folder/"batches.orp",standard=(ex/"step_capacity.json",
                    ex/"contracts/family_optimal.json",ex/"analysis/increments.json",[]))
        source = files["batches.orp"]
        self.run_case("parent",source,action="check",**opts)
        r,f,c = self.run_case("child",source,**opts)
        self.assertEqual(r["status"],"open")
        self.assertEqual(f["direct"],["cut0"])
        self.assertTrue(f["cold_checked"])
        self.assertNotIn("cut0",f["work"]["hits"])
        self.assertIn("cut3",f["work"]["hits"])
        self.assertIn(0,f["work"]["excluded"])
        self.assertIn("familyBound",f["blocked"])
        self.assertEqual([a["stage"] for a in c["modules"]["attempts"] if a["domain"]=="composition"],
                         ["shared","isolated","root","cold"])

    def test_rejected_retry_never_imported(self):
        (self.folder/"Shared.orp").write_text(BASE)
        opts = dict(entry=self.folder/"Trial.orp",action="lemmas")
        self.run_case("parent",ENTRY,**opts)
        # Deliberately misroute a failed lemma. Both audits still run in real Lean.
        with patch.object(cut_modules,"independent",return_value=["twice","bad"]):
            r,f,c = self.run_case("retry",ENTRY,**opts)
        self.assertEqual(r["status"],"open")
        self.assertEqual(f["math_work"]["hits"],[])
        self.assertFalse(f["math_work"]["cold_checked"])
        self.assertEqual([a["status"] for a in f["math_work"]["attempts"]],["open","open"])
        self.assertEqual([a["stage"] for a in c["modules"]["attempts"]],["shared","isolated","cold"])

    def test_closure_and_missing_hints(self):
        rows = dict(base=([],[]),bad=(["base"],["a"]),child=(["bad"],["b"]),
                    good=(["base"],["c"]),other=([],["d"]))
        self.assertEqual(cut_modules.independent(rows,dict(a=["sorryAx"],b=[],c=[])),["base","good"])
        self.assertEqual(cut_modules.independent(rows,{}),[])
        self.assertEqual(cut_modules.independent(rows,dict(d=[])),["other"])
