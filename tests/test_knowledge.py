from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import unittest

from core.knowledge import Catalog
from core.math import Diagnostic, load
from formal.capacity import render
from formal.kernel import ROOT as LEAN, build, check_module
from frontends.knowledge import LIBRARY, capacity_query, network_query
from library.allocation.data import snapshot
from library.allocation.model import formulate
from library.capacity import Capacity

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


class KnowledgeTests(unittest.TestCase):
    def setUp(self):
        self.spec = load(LIBRARY)
        self.catalog = Catalog(self.spec)
        self.snapshot = snapshot(load(EXAMPLES / "production/task.json"), "repair2")
        self.context = Capacity.from_snapshot(self.snapshot)
        self.selection = self.context.select(["H"])

    def test_forward_matching_and_directions(self):
        model = formulate(self.snapshot)[1]
        result = network_query(self.catalog, model, replay=True)
        entry, = result["matches"]
        self.assertEqual(entry["status"], "requires_replay")
        self.assertEqual(result["replay"]["result"]["lower"], (14, 2))
        self.assertEqual(self.catalog.search(result["facts"], ["solve", model.network.id, "maximize"]), [])
        missing, = self.catalog.search(result["facts"][:1])
        self.assertEqual(missing["outstanding"], [["balanced", model.network.id],
                                                  ["nonnegative_costs", model.network.id]])

    def test_reverse_and_instance_isolation(self):
        s = self.selection
        facts = [s.facts()[0], *self.context.select(["C"]).facts()[1:]]
        matches = self.catalog.search(facts, s.goal())
        self.assertEqual(len(matches), 3)
        by_id = {m["entry"]: m for m in matches}
        lemma = by_id["reserve_floor@1"]
        self.assertEqual(lemma["status"], "missing_premises")
        self.assertEqual(lemma["unbound"], ["$c"])
        self.assertEqual(len(lemma["outstanding"]), 2)
        self.assertEqual(by_id["historical_routes@1"]["status"], "suggestion_only")
        self.assertEqual(by_id["aggregate_capacity@1"]["status"], "missing_premises")

    def test_no_status_import(self):
        self.spec["entries"][0]["proved"] = True
        with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
            Catalog(self.spec)
        with self.assertRaisesRegex(Diagnostic, "E_SORT"):
            self.catalog.search([["delivery", "x", "group", True]])
        with self.assertRaisesRegex(Diagnostic, "E_BINDER"):
            spec = load(LIBRARY)
            spec["entries"][1]["binders"]["$p"] = "Group"
            Catalog(spec)

    def test_withdrawal_and_cycle(self):
        depend = deepcopy(self.spec["entries"][1])
        depend.update(id="derived", dependencies=["reserve_floor@1"])
        self.spec["entries"].append(depend)
        catalog = Catalog(self.spec, withdrawn=["reserve_floor@1"])
        matches = catalog.search(self.selection.facts(), self.selection.goal())
        self.assertEqual({m["entry"]: m["status"] for m in matches},
                         {"historical_routes@1": "suggestion_only", "reserve_floor@1": "withdrawn",
                          "derived@1": "suggestion_only", "aggregate_capacity@1": "suggestion_only"})
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            capacity_query(catalog, self.selection, replay=True)
        self.assertEqual(catalog.search([["triangle", "other"]])[0]["status"], "requires_replay")
        self.spec["entries"][1]["dependencies"] = ["derived@1"]
        with self.assertRaisesRegex(Diagnostic, "E_DEPENDENCY"):
            Catalog(self.spec)

    def test_full_neighborhood_is_required(self):
        with self.assertRaisesRegex(Diagnostic, "E_NEIGHBORHOOD"):
            self.context.select(["B"], claimed=["N1", "X1"])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            render(replace(self.selection, regular=0))
        with self.assertRaisesRegex(Diagnostic, "E_GROUP"):
            self.context.select(["H", "H"])

    def test_cross_domain_kernel_check(self):
        warehouse = Capacity.read(load(EXAMPLES / "warehouse.json"))
        for selection, expected in [(self.selection, 1), (self.context.select(["H", "B", "C"]), 2),
                                    (warehouse.select(["West"]), 3)]:
            with self.subTest(selection=selection.id):
                replay = capacity_query(self.catalog, selection, replay=True)["replay"]
                self.assertEqual(replay["status"], "kernel_checked", replay.get("log"))
                self.assertEqual(replay["reserve_lower"], expected)
                self.assertEqual(set(replay["axioms"]), {"reserveFloor", "checkedReserve"})
                self.assertEqual(replay["selection"], selection.id)

    def test_method_has_no_proof_authority(self):
        warehouse = Capacity.read(load(EXAMPLES / "warehouse.json"))
        plan = capacity_query(self.catalog, self.selection)
        other = capacity_query(self.catalog, warehouse.select(["West"]))
        self.assertEqual(plan["method"]["status"], "proposal_only")
        self.assertEqual(plan["method"]["method"], other["method"]["method"])
        self.assertNotEqual(plan["method"]["pending"], other["method"]["pending"])
        self.assertNotIn("replay", other)
        self.spec["entries"][2]["theorem_ref"] = "self_declared"
        with self.assertRaisesRegex(Diagnostic, "E_METHOD"):
            Catalog(self.spec)

    def test_stronger_claim_cannot_reuse_lemma(self):
        source, _ = render(self.selection)
        forged = source.replace(": 1 ≤ (x1) := by", ": 2 ≤ (x1) := by")
        self.assertNotEqual(forged, source)
        build(LEAN)
        result, _, log = check_module(LEAN, forged, ("reserveFloor", "checkedReserve"))
        self.assertNotEqual(result, "accepted", log)
