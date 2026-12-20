"""Regression for the public SchedulingLab transfer. All primary failures count."""
from copy import deepcopy
from unittest import TestCase

from core.math import Diagnostic
from tests.p7.jobs import (MANIFEST, MODEL, TASK, check_predecessor, check_window, independent, read_fixture,
                           study, window_proof)
from tests.p7.transfer import window


class Jobs(TestCase):
    def test_external_instances_and_transfer_controls(self):
        report = study()
        self.assertFalse(report["blind"])
        self.assertEqual(report["proof"]["status"], "accepted")
        self.assertEqual(len(report["proof"]["axioms"]), 13)
        self.assertNotIn("sorryAx", str(report["proof"]["axioms"]))
        controls = report["b03"]["controls"]
        self.assertEqual([c["outcome"] for c in controls], ["checked", "open", "open"])
        self.assertEqual([len(c["trials"]) for c in controls], [23, 1, 32])
        self.assertEqual(controls[0]["proof"]["status"], "kernel_ratio_checked")
        self.assertEqual(controls[0]["checked"]["weights"], [1, 3, 5, 0, 0, 0])
        method = controls[0]["trials"][-1]["binding"]["revision"]
        expected = {
            "ta01": (1596, 1491, 977, 1168), "ta41": (2925, 2620, 1830, 1850),
            "ta71": (6999, 6036, 5464, 5464), "dmu41": (5223, 4516, 2193, 2839),
            "dmu61": (9766, 7363, 4426, 4886), "dmu76": (11636, 9778, 5493, 6329)}
        self.assertEqual([r["id"] for r in report["jobs"]], list(expected))
        for row in report["jobs"]:
            full, fixed, manual = row["controls"]
            self.assertEqual(full["trials"][-1]["binding"]["revision"], method)
            self.assertEqual(full["window"], manual["window"])
            self.assertEqual(manual["checked"]["weights"], [1, 1, 1])
            self.assertLessEqual(fixed["window"]["lower"], full["window"]["lower"])
            self.assertIn(full["declaration"], report["proof"]["axioms"])
            if row["id"] == "ta71":
                for primary in row["primary"].values():
                    self.assertEqual(primary["status"], "incomplete")
                    self.assertEqual(primary["diagnostic"]["code"], "E_FUEL")
                self.assertTrue(row["extended"])
            else:
                self.assertFalse(row["extended"])
            runs = row["extended"] or row["primary"]
            cyclic, earliest = runs["cyclic"], runs["earliest"]
            self.assertEqual((cyclic["makespan"], earliest["makespan"], earliest["lower"],
                              full["window"]["lower"]), expected[row["id"]])
            self.assertEqual(earliest["status"], "miss" if row["id"] == "dmu41" else "within_bound")
            self.assertTrue(earliest["twice_window"])
            for result in runs.values():
                self.assertEqual(result["family"], "open")
                self.assertEqual(result["interpreter_exit"]["reason"], "enumeration_limit")
                self.assertTrue(result["replayed"])

    def test_damage_input_machine_mapping_and_schedules(self):
        with self.assertRaisesRegex(ValueError, "changed pre-selection"):
            check_predecessor(dict(additions={}))
        row = MANIFEST["instances"][0]
        with self.assertRaisesRegex(ValueError, "changed benchmark"):
            read_fixture(dict(row, blob="0"*40))
        data = read_fixture(row)
        wrong = deepcopy(data)
        wrong["slot"][0] = wrong["slot"][1]
        with self.assertRaisesRegex(Diagnostic, "E_ASSUMPTION"):
            MODEL.bind(wrong)
        small = dict(count=4, jobs=2, machines=2, links=1, duration=[2, 1, 1, 2],
                     device=[0, 1, 0, 1], slot=[0, 2, 1, 3])
        instance = MODEL.bind(small)
        self.assertEqual(TASK.guarantee.bound.evaluate(small), 3)
        self.assertTrue(instance.evaluate(dict(x=[0,2,2,3])).feasible)
        for times, reason in (([0,1,2,3], "precedence"), ([0,2,0,3], "overlap")):
            self.assertFalse(instance.evaluate(dict(x=times)).feasible)
            with self.assertRaisesRegex(ValueError, reason):
                independent(small, times)

    def test_window_requires_distinct_indices_and_real_predecessors(self):
        data = read_fixture(MANIFEST["instances"][0])
        w = window(data, True)
        self.assertEqual(sum(check_window(data, w)), w["load"])
        for bad in (dict(w, indices=w["indices"]*2), dict(w, release=2000001),
                    dict(w, tail=2000001), dict(w, lower=w["lower"]+1)):
            with self.assertRaises(ValueError):
                window_proof([(data, bad)])
