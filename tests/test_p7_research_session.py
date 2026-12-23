"""Use public inputs only. No policy feedback from the independent enumeration."""
from copy import deepcopy
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity, load
from frontends import research_session as session
from tests.p7.unweighted import PIN, ROOT

DATA = load(ROOT/"examples/p7/session/graph.json")
GOAL = load(ROOT/"examples/research/goal.json")


def study(data=DATA, goal=GOAL, budget=24, **options):
    return session.run(data, goal, baseline=PIN, budget=budget, **options)


class Sessions(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prefix = study(rounds=1)
        cls.digest = identity(session.SCHEMA, cls.prefix)

    def test_repair_and_replay(self):
        first, = self.prefix["attempts"]
        self.assertEqual(first["diagnostic"]["actual"], "counterexample")
        self.assertFalse(first["adopted"])
        self.assertEqual(self.prefix["spent"], 18)
        full = study(prior=self.prefix, expected=self.digest)
        self.assertEqual(study(), full)
        self.assertEqual(full["spent"], 21)
        self.assertEqual(full["remaining"], 3)
        self.assertEqual(full["graph"]["goals"]["original"]["selected"], "apply/round.0")
        self.assertEqual(full["seed"]["application"], "apply/dual.1")
        failed, fixed = full["attempts"]
        self.assertEqual(failed, first)
        self.assertEqual((fixed["feedback"], fixed["reason"]), (failed["id"], "protect_feasibility"))
        self.assertEqual(fixed["status"], "kernel_ratio_checked")
        self.assertIn("checkedOriginal", fixed["kernel"]["axioms"])
        self.assertEqual(fixed["execution"]["instance"], full["graph"]["task"]["instance"])
        self.assertEqual(full["recommendation"], fixed["id"])
        self.assertEqual(session.value(full["seed"]["cost"]), 4)
        x = fixed["answer"]["x"]
        self.assertTrue(all(x[i] or x[j] for i,j in DATA["edges"]))
        optimum = min(sum(bits) for bits in product((0,1), repeat=5)
                      if all(bits[i] or bits[j] for i,j in DATA["edges"]))
        self.assertEqual(session.value(full["cost"]), sum(x))
        self.assertEqual(sum(x), optimum)
        self.assertEqual(full["acceptance"], "open")

    def test_budget_and_prefix_binding(self):
        for options in [dict(budget=25), dict(rounds=0), dict(absent=["tight_endpoints@1"]),
                        dict(data=dict(DATA, weights=[2,1,1,1,1])), dict(goal=dict(GOAL, allow=[]))]:
            with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                study(prior=self.prefix, expected=self.digest, **options)
        forged = deepcopy(self.prefix)
        forged["attempts"].clear()
        for digest in (self.digest, identity(session.SCHEMA, forged)):
            with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
                study(prior=forged, expected=digest)
        capped = study(budget=18)
        self.assertEqual(capped["stop"], "budget")
        self.assertFalse(capped["attempts"])
        self.assertEqual(capped["spent"], 16)
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            study(budget=True)

    def test_different_route_and_successful_parent(self):
        result = study(absent=["tight_endpoints@1"])
        self.assertEqual(result["seed"]["application"], "apply/round.0")
        first, second = result["attempts"]
        self.assertTrue(first["adopted"])
        self.assertEqual(second["parent"], first["id"])
        self.assertEqual(second["reason"], "extend_single_edit")
        self.assertEqual(session.value(result["cost"]), 3)
        self.assertEqual(second["kernel"]["status"], "kernel_ratio_checked")
        self.assertEqual(result["recommendation"], second["id"])

    def test_no_authority_or_no_proof(self):
        with patch.object(session, "refine", side_effect=AssertionError):
            for row in [study(goal=dict(GOAL, allow=[])), study(budget=0),
                        study(withdraw=["round.0.optimal", "dual.1.bound"])]:
                self.assertIsNone(row["recommendation"])
                self.assertEqual(row["attempts"], [])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            study(goal=dict(GOAL, scope="family"))
        with patch.object(session, "verify_ratio", return_value=dict(status="open")):
            row = study()
        self.assertEqual(row["recommendation"], row["seed"]["id"])
        self.assertEqual(row["stop"], "unresolved")
        self.assertNotIn("cost", row["attempts"][-1])

    def test_no_improvement_keeps_first_proof(self):
        row = study(load(session.ROOT/"triangle.json"))
        self.assertEqual(row["recommendation"], row["seed"]["id"])
        self.assertEqual(row["attempts"][-1]["cost"], row["cost"])
        self.assertFalse(row["attempts"][-1]["adopted"])
