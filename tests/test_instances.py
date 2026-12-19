"""A revision is rebuilt from input objects. Only an exact live kernel receipt can be reused."""
from copy import deepcopy
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from core.derivation import Derivation
from core.knowledge import Catalog
from core.math import Diagnostic, load
from formal.instances import Session
from formal.kernel import check_module
from frontends.proofs import compare, history
from library.capacity import Capacity
from library.instances import CATALOG, revise

EX = Path(__file__).resolve().parents[1] / "examples"
FACTORY = "apply/factory/reserve_floor@1"
WEST = "apply/warehouse/reserve_floor@1"
DIRECT = "apply/warehouse/direct_sum"
DISTANCE = "apply/distance/three_leg_shortcut@1"


class Instances(unittest.TestCase):
    def setUp(self):
        self.session = Session()
        self.base = load(EX / "proofs/base.json")
        self.withdraw = load(EX / "proofs/withdraw.json")
        self.local = load(EX / "proofs/local.json")
        self.data = dict(orders=load(EX / "production/task.json"), depots=load(EX / "warehouse.json"),
                         metric=load(EX / "structures/distance.json"), line=load(EX / "structures/line.json"),
                         shorten=load(EX / "structures/shortcut.json"))

    def check(self, plan, **options):
        return revise(self.session, plan, self.data, **options)

    def test_withdrawal_reselects_independent_path_and_matches_cold_replay(self):
        base = self.check(self.base)
        self.assertEqual(base["status"], "proved")
        self.assertEqual(set(base["work"]["checked"]), {FACTORY, WEST, DIRECT, DISTANCE})
        self.assertNotIn("reserveFloor", base["nodes"][DIRECT]["proof"]["target_source"])
        self.assertEqual(base["nodes"][DIRECT]["statement"]["expected_type"],
                         base["nodes"][WEST]["statement"]["expected_type"])
        self.assertEqual(base["nodes"][WEST]["statement"]["claim"]["reserve_lower"], 3)
        self.assertEqual(base["nodes"][FACTORY]["statement"]["claim"]["reserve_lower"], 1)
        with patch("formal.instances.check_module", side_effect=AssertionError("unnecessary replay")):
            changed = self.check(self.withdraw)
        self.assertEqual(changed["status"], "incomplete")
        self.assertEqual(set(changed["work"]["reused"]), {DIRECT, DISTANCE})
        self.assertEqual(set(changed["work"]["blocked"]), {WEST, FACTORY})
        self.assertEqual(changed["goals"]["warehouse"]["selected"], DIRECT)
        self.assertEqual(changed["goals"]["factory"]["status"], "open")
        self.assertEqual(changed["goals"]["distance"], base["goals"]["distance"])
        edges = changed["impact"]["before"]
        self.assertEqual(set(edges["entry/reserve_floor@1"]), {FACTORY, WEST, "entry/aggregate_capacity@1"})
        self.assertEqual(edges[WEST], ["goal/warehouse"])
        self.assertNotIn(DISTANCE, edges)
        self.assertNotIn("goal/warehouse", changed["impact"]["after"])
        cold = self.check(self.withdraw, cold=True)
        self.assertEqual(cold["nodes"], changed["nodes"])
        self.assertEqual(cold["goals"], changed["goals"])
        self.assertEqual(set(cold["work"]["checked"]), {DIRECT, DISTANCE})
        restored = self.check(self.base)
        self.assertEqual(set(restored["work"]["checked"]), {FACTORY, WEST})

    def test_changed_input_same_bound_and_missing_fact(self):
        self.base["goals"].pop("distance")
        original = self.check(self.base)
        self.data["depots"]["requests"]["West"] += 1
        self.data["depots"]["regular"]["Depot"] += 1
        updated = self.check(self.base)
        self.assertEqual(updated["work"]["reused"], [FACTORY])
        self.assertEqual(set(updated["work"]["checked"]), {WEST, DIRECT})
        self.assertNotEqual(original["goals"]["warehouse"]["id"], updated["goals"]["warehouse"]["id"])
        self.assertEqual(updated["nodes"][WEST]["statement"]["claim"]["reserve_lower"], 3)
        self.base["goals"]["warehouse"]["withhold"] = ["regular_capacity"]
        missing = self.check(self.base)
        binding = missing["nodes"][WEST]["statement"]["binding"]
        self.assertEqual(binding["unbound"], ["$c"])
        self.assertEqual(binding["outstanding"][0][0], "regular_capacity")
        self.assertEqual(missing["goals"]["warehouse"]["status"], "open")
        self.assertEqual(missing["goals"]["factory"], original["goals"]["factory"])
        self.assertEqual(missing["work"]["checked"], [])
        self.assertEqual(set(missing["impact"]["before"]["fact/warehouse/regular_capacity"]), {WEST, DIRECT})

    def test_bad_law_blocks_application_without_refuting_target(self):
        self.data["line"] = load(EX / "structures/violating.json")
        bad = self.check(self.local)
        fact = bad["nodes"]["fact/example/triangle"]
        self.assertEqual(fact["status"], "refuted")
        self.assertEqual(fact["statement"]["witness"]["counterexample"]["arguments"], [0, 1, 2])
        self.assertEqual(bad["goals"]["example"]["status"], "open")
        self.assertEqual(bad["work"]["checked"], [])
        self.local["goals"]["example"]["withhold"] = ["triangle"]
        missing = self.check(self.local)
        self.assertEqual(missing["nodes"]["fact/example/triangle"]["status"], "missing")

    def test_user_theorem_substitution_changed_rule_and_removal(self):
        original = self.check(self.local)
        self.assertEqual(original["status"], "proved")
        app = "apply/example/myShortcut@1"
        self.assertEqual(original["nodes"][app]["statement"]["binding"]["instantiations"],
                         ((0, (0, 1, 3)), (0, (1, 2, 3))))
        self.data["shorten"]["uses"][0]["at"] = ["a", "c", "d"]
        failed = self.check(self.local)
        self.assertEqual(failed["status"], "incomplete")
        self.assertEqual(failed["work"]["checked"], [app])
        self.assertNotEqual(failed["nodes"][app]["status"], "proved")
        self.assertIn("entry/myShortcut@1", failed["impact"]["roots"])
        removed = self.check(self.base, checks=0)
        self.assertIn("goal/example", removed["changes"]["removed"])
        self.assertEqual(removed["impact"]["before"]["entry/myShortcut@1"], [app])
        self.assertEqual(removed["impact"]["before"][app], ["goal/example"])

    def test_user_defined_operation_and_alternate_laws(self):
        op = ["call", "units", "j"]
        body = ["<=", op, ["+", op, 1]]
        law = dict(forall=["j"], body=body)
        self.data.update(metric=dict(schema="orproof.structure.v1", operations={"units": 1}, laws={"step": law}),
                         line=dict(schema="orproof.structure-instance.v1", size=2, tables={"units": [4, 8]}),
                         shorten=dict(schema="orproof.theorem.v1", uses=[dict(law="step", at=["j"])],
                                      conclusion=law),
                         direct=dict(schema="orproof.theorem.v1", uses=[], conclusion=deepcopy(law)))
        self.local["rules"]["arithmetic@1"] = dict(structure="metric", theorem="direct")
        self.local["goals"]["example"]["routes"].append("arithmetic@1")
        self.local["goals"]["example"]["withhold"] = ["step"]
        r = self.check(self.local)
        self.assertEqual(r["goals"]["example"]["selected"], "apply/example/arithmetic@1")
        self.data["direct"]["conclusion"]["body"][2][2] = 5
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            self.check(self.local)

    def test_failed_checks_never_cached_and_return_values_are_isolated(self):
        timed = subprocess.TimeoutExpired("lean", 1)
        with patch("formal.instances.check_module", side_effect=timed):
            interrupted = self.check(self.local)
        self.assertEqual(interrupted["goals"]["example"]["status"], "unknown")
        blocked = self.check(self.local, checks=0)
        self.assertEqual(blocked["work"]["deferred"], ["apply/example/myShortcut@1"])
        accepted = self.check(self.local)
        self.assertEqual(accepted["status"], "proved")
        accepted["nodes"]["apply/example/myShortcut@1"]["proof"]["target_source"] = "forged"
        accepted["goals"]["example"]["status"] = "refuted"
        fresh = self.check(self.local, checks=0)
        self.assertEqual(fresh["status"], "proved")
        self.assertNotEqual(fresh["nodes"]["apply/example/myShortcut@1"]["proof"]["target_source"], "forged")
        with patch("formal.instances.build", return_value="changed environment"):
            changed = self.check(self.local, checks=0)
        self.assertEqual(changed["status"], "incomplete")
        self.assertEqual(changed["work"]["reused"], [])

    def test_evidence_files_are_not_authority(self):
        report = history([self.local], self.data)
        self.assertEqual(report["status"], "proved")
        forged = deepcopy(report)
        forged["revisions"][0]["nodes"]["apply/example/myShortcut@1"]["parents"] = []
        with patch("formal.instances.check_module", wraps=check_module) as actual:
            rebuilt = history([self.local], self.data)
            actual.assert_called_once()
        self.assertEqual(compare(rebuilt, report)["status"], "matched")
        self.assertEqual(compare(rebuilt, forged)["changed"], ["/revisions/0/nodes"])
        self.local["goals"]["example"]["proved"] = True
        with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
            self.check(self.local)

    def test_wrong_catalog_signature_and_cross_goal_application(self):
        spec = load(CATALOG)
        spec["entries"][1]["premises"].pop()
        with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
            Capacity.read(self.data["depots"]).select(["West"]).match(Catalog(spec))
        graph = Derivation()
        graph.add("a", "application", dict(claim=["cost", 1]), "proved")
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            graph.resolve("g", ["cost", 2], ["a"])
        with self.assertRaisesRegex(Diagnostic, "E_DEPENDENCY"):
            graph.add("b", "fact", {}, "proved", ["b"])
