"""Check the exact claims in the seven M1 extension examples, including prohibited weakenings."""
from copy import deepcopy
from pathlib import Path
from unittest import TestCase

from core.analysis.scopes import inspect_scope
from core.math import Diagnostic, load
from frontends.task import compile_task

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT/"examples/scopes"


def example(name):
    return load(EX/(name+".json")), load(EX/(name+"-candidate.json"))


def rat(n, d=1):
    return {"rat":[n, d]}


class Scopes(TestCase):
    def test_no_profile_can_be_silently_executed_as_a_direct_model(self):
        for name in ("quartic", "quadratic", "expected", "online", "inventory", "single-item", "facility"):
            s, c = example(name)
            result = inspect_scope(s, c)
            self.assertTrue(result["gaps"])
            self.assertEqual((result["formal"], result["program"], result["publication"]),
                             ("open", "not_compiled", "withheld"))
            self.assertEqual(result["model"], s["model"])
            with self.assertRaises(Diagnostic):
                compile_task(ROOT, s)
            with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
                inspect_scope(s, dict(c, proved=True))

    def test_stationary_does_not_identify_the_best_point(self):
        s, c = example("quartic")
        r = inspect_scope(s, c)["result"]
        self.assertTrue(r["stationary"])
        self.assertEqual((r["value"], r["better_point"], r["global_status"]), (rat(1), 1, "refuted"))
        m = inspect_scope(s, dict(point=1, comparators=[0]))["result"]
        self.assertEqual(m["value"], rat(0))
        self.assertEqual(m["global_status"], "open")
        with self.assertRaisesRegex(Diagnostic, "/candidate/point"):
            inspect_scope(s, dict(point=0, comparators=[3]))
        before = inspect_scope(s)["scope"]
        s["model"]["claim"] = "local"
        self.assertNotEqual(before, inspect_scope(s)["scope"])

    def test_convexity_changes_with_the_quadratic_and_stop_is_separate(self):
        s, c = example("quadratic")
        r = inspect_scope(s, c)
        self.assertEqual(r["result"]["convexity"], "nonnegative_second_derivative")
        self.assertIn("iteration_and_stopping_evidence", r["gaps"])
        self.assertEqual(r["result"]["global_status"], "open")
        s["model"]["coefficients"][2] = -1
        with self.assertRaisesRegex(Diagnostic, "E_CONVEXITY"):
            inspect_scope(s, c)
        s["model"]["coefficients"][2] = 1
        s["model"]["stop"]["tolerance"] = -1
        with self.assertRaisesRegex(Diagnostic, "tolerance"):
            inspect_scope(s)

    def test_exact_mass_and_nonanticipativity(self):
        s, c = example("expected")
        r = inspect_scope(s, c)["result"]
        self.assertEqual((r["policies"], r["mass"]), (3, rat(1)))
        self.assertEqual([p["value"] for p in r["front"]], [[rat(1)]])
        with self.assertRaisesRegex(Diagnostic, "E_FUTURE"):
            inspect_scope(s, dict(policies=[[dict(q=0), dict(q=2)]]))
        s["model"]["histories"][0]["probability"] = rat(1, 4)
        with self.assertRaisesRegex(Diagnostic, "E_MASS"):
            inspect_scope(s)
        s["model"]["histories"][1]["probability"] = rat(3, 4)
        self.assertEqual(inspect_scope(s)["result"]["front"][0]["value"], [rat(1, 2)])

    def test_online_visible_prefix_and_later_actions(self):
        s, c = example("online")
        with self.assertRaisesRegex(Diagnostic, "E_FUTURE"):
            inspect_scope(s, dict(policies=[[dict(q=0), dict(q=2)]]))
        r = inspect_scope(s, c)["result"]
        self.assertEqual(r["information"]["q"]["classes"], [[0, 1]])
        self.assertEqual(r["front"][0]["value"], [rat(1)])
        s["model"]["decisions"]["q"]["stage"] = 1
        r = inspect_scope(s, dict(policies=[[dict(q=0), dict(q=2)]]))["result"]
        self.assertEqual(r["information"]["q"]["classes"], [[0], [1]])
        self.assertEqual(r["front"][0]["value"], [rat(0)])
        s["model"]["adversary"] = "adaptive"
        with self.assertRaisesRegex(Diagnostic, "/adversary"):
            inspect_scope(s)

    def test_pareto_order_and_frontier_scope(self):
        s, c = example("inventory")
        r = inspect_scope(s, c)["result"]
        self.assertEqual([v["value"] for v in r["front"]],
                         [[rat(0),rat(1)], [rat(1,2),rat(1,2)], [rat(1),rat(0)]])
        c["policies"].pop()
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            inspect_scope(s, c)
        s["model"]["request"] = "efficient_point"
        inspect_scope(s, dict(policies=[c["policies"][0]]))
        s["model"]["objectives"][1]["direction"] = "maximize"
        self.assertEqual(len(inspect_scope(s)["result"]["front"]), 1)
        with self.assertRaisesRegex(Diagnostic, "E_DOMINATED"):
            inspect_scope(s, c)
        s["model"]["order"] = "scalar"
        with self.assertRaisesRegex(Diagnostic, "/order"):
            inspect_scope(s)

    def test_stage_separation_and_recovery(self):
        s, c = example("single-item")
        r = inspect_scope(s, c)["result"]
        self.assertEqual(r["value"], rat(3))
        self.assertEqual(r["actions"], ["take"])
        for candidate in [dict(value=6, actions=["take"]), dict(value=6, actions=["take", "take"]),
                          dict(value=0, actions=["skip"])]:
            with self.assertRaisesRegex(Diagnostic, "E_RECOVERY"):
                inspect_scope(s, candidate)
        s["model"]["stages"].append(deepcopy(s["model"]["stages"][0]))
        self.assertEqual(inspect_scope(s)["result"]["value"], rat(6))
        s["model"]["stages"][0].pop(0)
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            inspect_scope(s)

    def test_all_subproblems_fixed_cost_and_shared_capacity(self):
        s, c = example("facility")
        result = inspect_scope(s, c)["result"]
        self.assertEqual((result["cost"], result["lower_bound"]), (rat(10), "open"))
        with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
            inspect_scope(s, dict(c, claim="lower_bound"))
        with self.assertRaisesRegex(Diagnostic, "E_RECOVERY"):
            inspect_scope(s, dict(c, value=4))
        with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
            inspect_scope(s, dict(c, parts={"A":c["parts"]["A"]}))
        c["parts"]["B"]["status"] = "timeout"
        with self.assertRaisesRegex(Diagnostic, "E_OPEN"):
            inspect_scope(s, c)
        c["parts"]["B"] = dict(status="feasible", flow=dict(east=2, west=0))
        with self.assertRaisesRegex(Diagnostic, "E_COUPLING"):
            inspect_scope(s, c)
        s["model"]["bound"] = "upper"
        with self.assertRaisesRegex(Diagnostic, "/bound"):
            inspect_scope(s, c)
