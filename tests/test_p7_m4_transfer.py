"""Public transfer controls. No stored solution is supplied to the search."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import identity, load
from core.semantics import points, source_value
from tests.p7 import m4_transfer as m


class Transfer(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = m.manifest()
        cls.public = {name:load(m.PUBLIC/(name+".json")) for name in m.CASES}

    def test_full_box_and_same_policy(self):
        for name, task in self.public.items():
            with self.subTest(case=name):
                spec, study = m.specification(task)
                proc = study.space.seed.program.procedures[0]
                ret = dict(proc.blocks[-1].args)
                domain = [tuple(ret[k].evaluate({proc.blocks[2].args[0]:i}) for k in study.ir.order)
                          for i in range(spec["constructor"]["extent"])]
                expected = list(points(task["model"]))
                self.assertCountEqual(domain, expected)
                for mode in self.plan["modes"]:
                    plan, trace = m.matrix.generate(spec, mode, "full", load(m.matrix.gap.CATALOG), 64)
                    self.assertEqual(trace["parent"], study.parent)
                    self.assertEqual(trace["graph"]["budget"], 64)
                    if mode == "structure":
                        self.assertEqual(plan["choices"][-1]["method"], "project_cost_and_scan")
                        self.assertEqual(trace["status"], "awaiting_lean")
                        self.assertTrue(trace["routes"][-1]["comparison"]["sufficient"])
                    else:
                        self.assertFalse(any(route["status"] == "proved" for route in trace["routes"]))

    def test_broken_decisions(self):
        for key, bad, rule in [
                ("B07", [0, 0, 0, 1], "deadline"), ("B07", [1, 0, 0, 0], "visitA"),
                ("B08", [1, 0, 0, 1], "overlap"), ("B08", [0, 1, 1, 0], "precedence"),
                ("B05", [0, 0, 2], "capacityA"), ("B09", [0, 1, 1, 1], "prefixge")]:
            failed, _ = source_value(self.public[key]["model"], bad)
            self.assertEqual([r["rule"] for r in failed], [rule])
        # A single expensive set covers everything, yet exceeds twice a feasible cost.
        model = self.public["B06"]["model"]
        bad, high = source_value(model, [0, 0, 0, 1])
        good, low = source_value(model, [1, 0, 1, 0])
        self.assertFalse(bad or good)
        self.assertGreater(high, 2*low)

    def test_overlap_and_denominator(self):
        task = deepcopy(self.public["B05"])
        model = task["model"]
        model["objective"].reverse()
        model["variables"].reverse()
        for i, var in enumerate(model["variables"]):
            var["name"] = "v"+str(i)
        rows = model["scenarios"][0]["rows"]
        rows.reverse()
        for row in rows:
            row["coefficients"] = [-2*c for c in reversed(row["coefficients"])]
            row["sense"] = "ge" if row["sense"] == "le" else "le"
            row["rhs"] *= -2
        task["ratio"] = 2
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root/"a"
            path.write_text(json.dumps(task))
            bad = root/"bad"
            bad.write_bytes(b"{")
            paths = [path, bad, root/"missing"]
            pin = identity("m4.plan", self.plan)
            blobs, keys, stamp = m.batch(pin, paths, False)
            self.assertNotEqual(stamp, m.batch(pin, paths[::-1], False)[2])
            self.assertNotEqual(stamp, m.batch(pin, paths, True)[2])
            with patch.object(m, "trial", side_effect=AssertionError):
                ev = m.experiment(self.plan, blobs, keys, False, root/"run")["evidence"]
            self.assertEqual(ev["tasks"], 3)
            self.assertEqual([row["reason"] for row in ev["rows"]],
                             ["prior_exposure", "E_JSON", "missing_input"])
            self.assertEqual(ev["acceptance"], "open")
            self.assertEqual(ev["classification"], "unattested")

    def test_duplicate_timeout_and_version_drift(self):
        task = deepcopy(self.public["B05"])
        task["model"]["scenarios"][0]["rows"][0]["rhs"] += 1
        raw = json.dumps(task).encode()
        keys = [m.sha256(raw).hexdigest()]*2
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            with patch.object(m.matrix, "supervise", return_value=({}, dict(interruption="timeout"))):
                ev = m.experiment(self.plan, [raw]*2, keys, False, root/"run")["evidence"]
            self.assertEqual([r["status"] for r in ev["rows"]], ["timeout", "rejected"])
            self.assertEqual(ev["structure_only"], [])
            self.assertEqual(ev["proved"], dict.fromkeys(self.plan["modes"], 0))
            with self.assertRaisesRegex(ValueError, "plan drift"):
                m.experiment(dict(self.plan, baseline="0"*64), [raw], keys[:1], False, root/"bad")
