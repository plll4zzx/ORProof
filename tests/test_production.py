from copy import deepcopy
from dataclasses import replace
from itertools import product
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from core.formulations import register
from core.math import Diagnostic, load
from frontends.production import analyze
from library.allocation.data import snapshot
from library.allocation.model import formulate, original
from tests.differential.production import run

TASK = Path(__file__).resolve().parents[1] / "examples/production/task.json"


class AllocationTests(unittest.TestCase):
    def setUp(self):
        self.spec = load(TASK)

    def test_archived_sources(self):
        for name, entry in {**self.spec["rules"], "data": self.spec["provenance"]}.items():
            path, caption = entry["source"].split("#")
            document = (TASK.parents[2] / path).read_text(encoding="utf8")
            self.assertIn("\n"+caption+". ", document)
            if name != "data":
                table = document.split(caption+". ", 1)[1].split("\n\n", 2)[1]
                self.assertIn("| "+name+" ", table)

    def test_all_cases(self):
        expected = dict(base=(6, 0), loss1=None, repair1=(8, 1), loss2=None, late=None,
                        repair2=(14, 2), reprice=(18, 2))
        for name, score in expected.items():
            with self.subTest(name=name):
                result = analyze(self.spec, name)
                direct = result["allocation"]
                self.assertEqual(direct["candidates"], 1000)
                self.assertEqual(direct["score"], score)
                self.assertEqual(result["flow"].get("lower"), score)
                self.assertEqual(result["release"], "withheld")
                self.assertEqual(result["pending_purchase"], name in ("repair1", "repair2", "late", "reprice"))

    def test_no_deadline_is_one_way(self):
        report = analyze(self.spec, "late", limit=5)
        self.assertEqual(report["allocation"]["status"], "unknown")
        self.assertEqual(report["status"], "infeasible")
        self.assertEqual(report["flow"]["encoded"]["shortage"], 1)
        relaxed = report["no_deadline"]
        self.assertEqual(relaxed["lower"], (10, 2))
        self.assertEqual(relaxed["original_status"], "unknown")
        self.assertEqual(relaxed["recovery"]["failed_rules"], ["BR03"])
        trace = report["formulations"]["no_deadline"]["rules"]["BR03"]
        self.assertEqual(trace["treatment"], "relaxed")
        self.assertEqual(trace["rule"]["source"], "docs/legacy/p5/production-case.md#Table 1-1-1")

    def test_snapshot_scope_and_repricing(self):
        report = analyze(self.spec, "repair2", limit=1)
        s = snapshot(self.spec, "reprice")
        old = report["flow"]["recovery"]["point"]
        self.assertEqual(original(s).evaluate(old)["score"], (19, 2))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            analyze(self.spec, "reprice", evidence=report["evidence"])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            analyze(self.spec, "loss2", evidence=report["evidence"])
        base = snapshot(self.spec, "loss2")
        self.spec["scenarios"]["repair2"]["price"][-1] += 1
        self.assertEqual(base.id, snapshot(self.spec, "loss2").id)

    def test_registration(self):
        forms, exact, relaxed = formulate(snapshot(self.spec, "late"))
        self.assertEqual(set(forms), {"allocation", "flow", "no_deadline"})
        self.assertEqual(len({f.root.id for f in forms.values()}), 1)
        for form in forms.values():
            self.assertEqual(len(form.trace()["rules"]), 6)
            self.assertEqual(len(form.objective_map), 2)
        self.assertEqual(exact.form.trace()["rows"]["arc/0/upper"], ["BR02", "BR05"])
        relaxed.form.require_transfer("lower")
        for forbidden in ("optimal", "feasible", "upper"):
            with self.assertRaisesRegex(Diagnostic, "E_TRANSFER"):
                relaxed.form.require_transfer(forbidden)
        with self.assertRaisesRegex(Diagnostic, "E_RELATION"):
            replace(relaxed.form, relation="exact")
        with self.assertRaisesRegex(Diagnostic, "E_MAP"):
            replace(exact.form, objective_map=("cost",))
        with self.assertRaisesRegex(Diagnostic, "E_TRACE"):
            replace(exact.form, links=exact.form.links[1:])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            register(original(snapshot(self.spec, "loss1")), [exact.form])

    def test_replay_without_solver(self):
        saved = json.loads(json.dumps(analyze(self.spec, "base", limit=1)))
        saved["status"] = "infeasible"
        with patch("library.allocation.model.solve", side_effect=AssertionError), \
                patch("frontends.production.enumerate_allocations", side_effect=AssertionError):
            result = analyze(self.spec, "base", evidence=saved["evidence"])
            self.assertEqual(result["status"], "optimal")
            saved["evidence"]["flow"]["evidence"]["flow"][0] -= 1
            with self.assertRaises(Diagnostic):
                analyze(self.spec, "base", evidence=saved["evidence"])

    def test_shape_units_lock_and_permission(self):
        for path, value, code in [
            (("units", "capacity"), "hour", "E_UNIT"),
            (("units", "demand"), "kg", "E_UNIT"),
            (("scenarios", "repair1", "capacity", 0), None, "E_TYPE"),
            (("scenarios", "repair1", "capacity", 0), 1, "E_PURCHASE"),
            (("scenarios", "repair1", "capacity", 2), 3, "E_PURCHASE"),
            (("scenarios", "repair1", "authorization"), "approved", "E_AUTHORITY"),
            (("scenarios", "repair1", "as_of"), "2026-12-20T09:00:00+08:00", "E_STALE"),
            (("locked", 0, 0), 3, "E_LOCK"),
            (("baseline", 0, 0), 1, "E_BASELINE"),
        ]:
            spec = deepcopy(self.spec)
            target = spec
            for component in path[:-1]:
                target = target[component]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaisesRegex(Diagnostic, code):
                snapshot(spec, "repair1")
        del self.spec["rules"]["BR03"]
        with self.assertRaisesRegex(Diagnostic, "/rules/BR03"):
            snapshot(self.spec, "base")

    def test_independent_encoding_all_feasible(self):
        _, exact, relaxed = formulate(snapshot(self.spec, "repair2"))
        options = [r for r in product(range(3), repeat=4) if sum(r) == 2]
        checked = 0
        for rows in product(options, repeat=3):
            point = dict(x=[x for r in rows for x in r])
            result = exact.form.root.evaluate(point)
            if not result["feasible"]:
                continue
            checked += 1
            for model in (exact, relaxed):
                decoded = model.decode(model.encode(point))
                self.assertEqual(decoded["score"], result["score"])
                self.assertEqual(decoded["point"], point)
        self.assertGreater(checked, 1)

    def test_noncanonical_split(self):
        _, model, _ = formulate(snapshot(self.spec, "base"))
        witness = model.candidate()["evidence"]
        flow = list(witness["flow"])
        k = model.cells[0][2]
        flow[k] -= 1
        flow[k+1] += 1
        decoded = model.decode(flow)
        self.assertEqual(decoded["encoded_score"], (6, 1))
        self.assertEqual(decoded["score"], (6, 0))
        self.assertEqual(decoded["normalization"], "retain_first")

    def test_same_cost_different_decision(self):
        forms, exact, _ = formulate(snapshot(self.spec, "base"))
        baseline = dict(x=[2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0])
        swap = dict(x=[2, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0])
        for point, expected in [(baseline, (6, 0)), (swap, (6, 2))]:
            result = exact.decode(exact.encode(point))
            self.assertTrue(result["feasible"])
            self.assertEqual(result["score"], expected)
        for f in forms.values():
            self.assertEqual([o["priority"] for o in f.trace()["objectives"]], [1, 2])
        candidate = exact.candidate()
        candidate["parameters"]["buckets"] = ["N1", "N2", "X2", "X1"]
        with self.assertRaisesRegex(Diagnostic, "/candidate/parameters/buckets"):
            exact.replay(candidate)

    def test_different_size_and_zero_demand(self):
        spec = dict(self.spec, buckets=["r"], orders=["item"], demand=[0], baseline=[[0]],
                    locked=[[0]], shifts=[1], deadlines=[1], purchase_limits=[0])
        spec["scenarios"]["base"].update(capacity=[0], price=[7])
        result = analyze(spec, "base")
        self.assertEqual(result["flow"]["lower"], (0, 0))
        self.assertEqual(result["allocation"]["candidates"], 1)

    def test_independent_grid(self):
        result = run()
        self.assertEqual((result["checked"], result["failed"]), (576, 0))
