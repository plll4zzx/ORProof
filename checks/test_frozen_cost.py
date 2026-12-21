"""Check the retained Q04 failure. Synthetic scans below are only reducer test fixtures."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from unittest import TestCase
from unittest.mock import Mock, patch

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
        previous = Path(__file__).resolve().parents[1]/"tests/p7/p7-close-seven.lock.json"
        self.assertEqual(self.raw["probe"],cost.INCOMPLETE_PROBE)
        self.assertEqual(cost.INCOMPLETE_PROBE,json.loads(previous.read_bytes())["files"]["checks/frozen_cost_probe.py"])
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

    def test_fresh_measurement_reduces_original_scans(self):
        data = cost.decision._read(cost.bound.BASE/"close-08/cost.json",
                                   "efaeba031a51aeb4036eb2e4b601fa36e79d3bfdabf926c52e8156cc6060d7a8")
        self.assertEqual(data["source"],cost.sources())
        result = cost.assess(data["attempts"],self.root)
        self.assertEqual(result,data["summary"])
        for name,group in data["attempts"].items():
            for mode,run in group.items():
                for index,row in enumerate(run["rows"]):
                    actual = result[name][mode][index]
                    scans = [s for s in row["scans"] if len(s)==5]
                    self.assertGreater(actual["verification_lean_scans"],0)
                    self.assertEqual(actual["peak_bytes"],max(s[2]+s[3] for s in scans))
                    self.assertEqual(actual["missed"],len(row["scans"])-len(scans))
        damaged = deepcopy(data["attempts"])
        scans = damaged["pack"]["incremental"]["rows"][1]["scans"]
        for scan in scans:
            if len(scan)==5:
                scan[4] = 0
        with self.assertRaises(ValueError):
            cost.assess(damaged,self.root)

    def test_incomplete_or_inconsistent(self):
        for key,value in (("commands",[]),("phases",{}),("solver_calls",1),("proof","0"*64),
                          ("visits",{}),("scans",[[0,1,10,0,0]]),("revision","other"),("wall_ns",1),
                          ("rechecked",[]),("conclusion",{})):
            attempts = self.fixture()
            attempts["schedule"]["cold"]["rows"][1][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                cost.assess(attempts,self.root)


class OwnChildren(TestCase):
    def setUp(self):
        try:
            with patch.object(sys,"path",sys.path[:]):
                from . import frozen_cost_probe
        except ModuleNotFoundError as exc:
            if exc.name!="psutil":
                raise
            self.skipTest("optional resource observation dependency unavailable")
        self.probe = frozen_cost_probe

    def test_direct_query_and_grandchild(self):
        probe = self.probe
        host = Mock(pid=10)
        children = {11:Mock(pid=11),12:Mock(pid=12)}
        children[11].ppid.return_value = 10
        children[12].ppid.return_value = 11
        table = {10:[11],11:[12],12:[]}
        with patch.object(sys,"platform","darwin"), patch.object(probe,"children_of",side_effect=table.get), \
                patch.object(probe.psutil,"Process",side_effect=children.get):
            self.assertEqual([p.pid for p in probe.descendants(host)],[11,12])
            host.children.assert_not_called()
            table[12] = [11]
            with self.assertRaises(OSError):
                list(probe.descendants(host))
            children[11].ppid.return_value = 20
            with self.assertRaises(OSError):
                list(probe.descendants(host))

    def test_local_child_identity(self):
        probe = self.probe
        if sys.platform!="darwin":
            self.skipTest("Darwin child inventory")
        with subprocess.Popen([sys.executable,"-I","-B","-c","input()"],stdin=subprocess.PIPE) as proc:
            try:
                self.assertIn(proc.pid,[p.pid for p in probe.descendants(probe.psutil.Process())])
            finally:
                proc.communicate(b"\n",timeout=10)
