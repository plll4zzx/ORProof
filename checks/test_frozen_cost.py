"""Check the retained Q04 failure. Synthetic scans below are only reducer test fixtures."""
from copy import deepcopy
from unittest import TestCase

from . import frozen_cost as cost


class FrozenCost(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = cost.decision._read(cost.bound.BASE/"close-07/cost-incomplete.json",
                                      "999656b211fe008addb3fcb0c2134e5ce16c7503079de898871e718d9fffc9eb")
        cls.tree = cost.candidate.checkout(cost.migration.CLIENT_FIX)
        cls.root = cls.tree.__enter__()
        cls.addClassCleanup(cls.tree.__exit__,None,None,None)

    def test_reject_unobserved_memory(self):
        self.assertEqual(self.raw["commit"],cost.migration.CLIENT_FIX)
        self.assertEqual(self.raw["probe"],cost.sources()[cost.PROBE.name])
        self.assertEqual(self.raw["archive"],cost.bound.TASKS)
        self.assertEqual(self.raw["status"],"missing_samples")
        scans = [s for group in self.raw["attempts"].values() for run in group.values()
                 for row in run["rows"] for s in row["scans"]]
        self.assertEqual((len(scans),sum(len(s)==5 for s in scans)),(1559,0))
        with self.assertRaisesRegex(ValueError,"missing samples"):
            cost.assess(self.raw["attempts"],self.root)
        result = cost.assess(self.raw["attempts"],self.root,missing=True)
        self.assertTrue(all(r["peak_bytes"] is None for case in result.values()
                            for rows in case.values() for r in rows))
        changed = deepcopy(self.raw["attempts"])
        changed["pack"]["cold"]["rows"][0]["visits"] = {}
        with self.assertRaises(ValueError):
            cost.assess(changed,self.root,missing=True)

    def fixture(self):
        attempts = deepcopy(self.raw["attempts"])
        for group in attempts.values():
            for run in group.values():
                for row in run["rows"]:
                    start = row["compile_ns"]+row["execute_ns"]
                    row["scans"] = [[0,1,100,0,0],[start,start+1,80,200,90]]
        return attempts

    def test_counts_and_simultaneous_peaks(self):
        result = cost.assess(self.fixture(),self.root)
        self.assertEqual(result["pack"]["incremental"][1]["rechecked"],2)
        self.assertEqual(result["schedule"]["cold"][1]["rechecked"],15)
        for modes in result.values():
            for rows in modes.values():
                for row in rows:
                    self.assertEqual(row["peak_bytes"],280)
                    self.assertEqual(row["finite_optimization_calls"],2)

    def test_incomplete_or_inconsistent(self):
        for key,value in (("commands",[]),("phases",{}),("solver_calls",1),("proof","0"*64),
                          ("visits",{}),("scans",[[0,1,10,0,0]]),("revision","other"),("wall_ns",1),
                          ("rechecked",[]),("conclusion",{})):
            attempts = self.fixture()
            attempts["schedule"]["cold"]["rows"][1][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                cost.assess(attempts,self.root)
