"""Public controls for feedback, budgets and solver-free replay."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof import branch_search as pilot
from tests.test_p7_branch_bytes import MODEL, packet
from tests.p7.sparse_scale import fixture


class Search(TestCase):
    def test_gap_then_split(self):
        with TemporaryDirectory() as t:
            root = Path(t)
            folder = root/"run"
            report = pilot.run(MODEL,folder)
            a,b = report["history"]
            self.assertEqual((a["lower"],a["upper"],b["status"]),(0,1,"kernel_optimal"))
            self.assertEqual(b["parent"],a["id"])
            self.assertEqual(pilot.replay(folder,root/"cold")["status"],"kernel_optimal")
            (folder/"0/proposal.json").write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError,"revision mismatch"):
                pilot.replay(folder,root/"stale")
            with self.assertRaises(FileExistsError):
                pilot.run(MODEL,folder)

    def test_visible_feedback(self):
        with TemporaryDirectory() as t:
            root = Path(t)
            seen = []
            def invalid(raw,req):
                seen.append(req)
                p = packet()
                del p["tree"]["right"]
                return p
            for group in pilot.GROUPS:
                seen.clear()
                r = pilot.run(MODEL,root/group,group,rounds=2,agent=invalid)
                retry = group in ("feedback","reuse")
                self.assertEqual(len(seen),2 if retry else 1)
                self.assertEqual(bool(seen[0]["components"]),group=="reuse")
                self.assertEqual("feasible" in seen[0],group!="solver")
                self.assertEqual((root/group/"0/feedback.json").exists(),group not in ("solver","result"))
                self.assertFalse(r["independent"])
                if retry:
                    self.assertIn("incomplete branch",seen[1]["feedback"]["error"])
                    self.assertEqual(r["status"],"round_limit")

    def test_budget_and_generalization(self):
        with TemporaryDirectory() as t:
            r = pilot.run(MODEL,Path(t)/"budget",calls=1)
            self.assertEqual((r["calls"],r["status"]),(1,"call budget"))
        raw = fixture(5,True)[0]
        search = pilot.Search(raw,40)
        x = search.candidate()
        doc = search.propose(x,None,[])
        self.assertEqual((doc["bound"],doc["value"]),(3,3))
        self.assertIsNotNone(pilot.branch_bytes.generate(raw,json.dumps(doc).encode()))
