"""Real Lean sessions across consecutive source revisions and trust boundaries."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from core.math import load
from orproof import revisions
from orproof.driver import ROOT,study
from orproof.revisions import History,series
from tests.test_p7_isolation import BASE,ENTRY
from tests.test_p7_cut_feedback import annotated


class Revisions(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.paths = []
        for i,expr in enumerate(["n == n","n <= n","n <= n + 1","n <= n + 2"]):
            folder = self.root/str(i)
            folder.mkdir()
            (folder/"Shared.orp").write_text(BASE)
            path = folder/"Trial.orp"
            path.write_text(ENTRY.replace("n == n",expr))
            self.paths.append(path)

    def step(self,session,i,previous=None):
        entry = self.paths[i]
        out = self.root/("r"+str(i))
        return session.study(None,entry.read_text(),out,previous=previous,entry=entry,action="lemmas")

    def test_consecutive_open_revisions(self):
        result = series(None,ENTRY,self.root/"compare",entry=self.paths[0],revisions=self.paths[1:],
                        action="lemmas",shared_policy="compare")
        rows = result["policies"]["session"]
        costs = load(self.root/"compare/cost.json")["policies"]
        self.assertEqual([costs[k]["count"] for k in ("cold","isolate","session")],[4,13,9])
        self.assertLess(costs["session"]["submitted_bytes"],costs["isolate"]["submitted_bytes"])
        self.assertEqual([r["status"] for r in rows],["open"]*4)
        for i in (2,3):
            self.assertEqual(rows[i]["retained"],{"math":["twice","good","separate"]})
            self.assertEqual(rows[i]["parent"],rows[i-1]["revision"])
            path = self.root/"compare/session"/str(i)
            f = load(path/"feedback.json")
            self.assertTrue(f["math_work"]["cold_checked"])
            self.assertEqual(f["blocked"],["math.dependent"])
            self.assertEqual(f["direct"],["math.bad"])
            self.assertEqual([a["stage"] for a in load(path/"cost.json")["modules"]["attempts"]],
                             ["root","cold"])

    def test_corrupt_seal_and_closed_session(self):
        with History() as h:
            self.step(h,0)
            self.step(h,1,self.root/"r0")
            h.seeds["math"].artifact += b"changed"
            r = self.step(h,2,self.root/"r1")
            self.assertEqual(r["issue"]["diagnostic"]["code"],"E_EVIDENCE")
            self.assertFalse(h.seeds)
            self.assertEqual(load(self.root/"r2/cost.json")["modules"]["count"],0)
        with self.assertRaises(ValueError):
            self.step(h,3,self.root/"r2")

    def test_dependency_change_and_parent_fork(self):
        with History() as h:
            self.step(h,0)
            self.step(h,1,self.root/"r0")
            with patch("orproof.revisions.getpid",return_value=h.pid+1), self.assertRaises(ValueError):
                self.step(h,2,self.root/"r1")
            # Same seed would fit, but the specified parent is not the last revision.
            fork = self.step(h,2,self.root/"r0")
            self.assertEqual(fork["math_work"]["attempts"][0]["stage"],"shared")
            (self.paths[3].parent/"Shared.orp").write_text(BASE.replace("2 * n","(2 * n)"))
            changed = self.step(h,3,self.root/"r2")
            self.assertFalse(changed["math_work"]["hits"])
            self.assertEqual(changed["math_work"]["changed"],["twice","bad","good","dependent","separate","edit"])
            self.assertFalse(h.seeds)

    def test_program_sections_and_math(self):
        files = annotated(False)
        for name,text in files.items():
            (self.root/name).write_text(text)
        entry = self.root/"batches.orp"
        ex = ROOT/"examples"
        opts = dict(entry=entry,standard=(ex/"step_capacity.json",ex/"contracts/family_optimal.json",
                                          ex/"analysis/increments.json",[]))
        source = entry.read_text()
        study(None,source,self.root/"parent",action="check",**opts)
        with History() as h:
            first = h.study(None,source,self.root/"one",previous=self.root/"parent",**opts)
            self.assertEqual(set(h.seeds),{"composition","math"})
            # Change the failed entry without changing the independent contracts.
            edited = source.replace("state count = 0","state count = 0 + 0")
            self.assertNotEqual(edited,source)
            second = h.study(None,edited,self.root/"two",previous=self.root/"one",**opts)
            self.assertNotEqual(first["revision"],second["revision"])
            f = load(self.root/"two/feedback.json")
            self.assertTrue(f["cold_checked"] and f["math_work"]["cold_checked"])
            self.assertEqual(f["math_work"]["parent_bytes"],0)
            self.assertEqual(f["work"]["parent_bytes"],0)
            self.assertIn("cut3",f["work"]["hits"])
            self.assertNotIn("cut0",f["work"]["hits"])
            # A loop contract is also read by other sections. Rebuild the affected batch.
            stronger = edited.replace("invariant 0 <= count","invariant 0 <= count invariant count <= 7")
            h.study(None,stronger,self.root/"three",previous=self.root/"two",**opts)
            third = load(self.root/"three/feedback.json")
            self.assertGreater(third["work"]["parent_bytes"],0)
            self.assertEqual(third["math_work"]["parent_bytes"],0)
            self.assertNotIn(1,third["work"]["sections"])

    def test_scope_keys_and_replay(self):
        # Vary one binding at a time, holding generated bytes fixed.
        with History() as history, patch.object(revisions,"_current") as current:
            current.get.return_value = history
            def scope(task="t",inventory="i",version="v",dependency="d"):
                report = dict(task=task,action="prove",inventory=inventory,depth=None)
                revisions.bind(report,dict(model=["input"]))
                return revisions.binding("math",version,"bytes",["lemma"],[dependency])
            for key in ("task","inventory","version","dependency"):
                self.assertNotEqual(scope(),scope(**{key:"other"}))
        # An accepted chain can be rebuilt, but a stale chain cannot supply evidence.
        for path in self.paths:
            (path.parent/"Shared.orp").write_text(BASE.replace("bad(n) =","bad(n) when 0 <= n ="))
            path.write_text(path.read_text().replace("dependent(n) =","dependent(n) when 0 <= n ="))
        def run(name,receipt=None):
            return series(None,self.paths[0].read_text(),self.root/name,entry=self.paths[0],
                          revisions=self.paths[1:3],action="lemmas",shared_policy="isolate",receipt=receipt)
        original = run("first")
        self.assertEqual(original["status"],"lemmas_checked")
        self.assertTrue(original["policies"]["session"][-1]["retained"])
        self.assertEqual(run("again",self.root/"first"),original)
        (self.root/"first/session/0/Replay.lean").write_text("invalid")
        with self.assertRaisesRegex(ValueError,"Replay.lean mismatch"):
            run("invalid",self.root/"first")
