"""Cross-check projected fixed decisions against the complete source delivery domain."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.math import Diagnostic, load
from formal.kernel import digest
from frontends.task import compile_task, execute
from library.allocation.projection import project

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT/"examples/tasks"


class FixedBindingTests(TestCase):
    def setUp(self):
        self.ab = load(EX/"periods-ab.json")
        self.bc = load(EX/"periods-bc.json")
        self.spec = load(ROOT/self.bc["imports"]["instance"]["path"])
        self.model = load(ROOT/self.bc["imports"]["problem"]["path"])
        tmp = TemporaryDirectory(dir=ROOT/".tools" if (ROOT/".tools").exists() else ROOT)
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)

    def replace(self, manifest, role, obj):
        path = self.folder/(role+".json")
        text = json.dumps(obj)
        path.write_bytes(text.encode("utf8"))
        manifest["imports"][role] = dict(path=path.relative_to(ROOT).as_posix(), sha256=digest(text))

    def test_same_program_opposite_quantifier_outcomes_and_cold_kernel(self):
        reports = []
        for manifest, counts, common in [(self.ab, {"A": 2, "B": 1}, 0), (self.bc, {"B": 1, "C": 3}, 1)]:
            r = execute(ROOT, manifest, [], prove=True)
            reports.append(r)
            checked = r["execution"]["projection"]
            self.assertEqual(checked["individual"], counts)
            self.assertEqual((checked["common"], checked["checked"]), (common, 1000))
            self.assertEqual(checked["publication"], "withheld")
            self.assertEqual(checked["business_optimality"], "open")
            self.assertEqual(r["proof"]["checked_points"], 27)
            self.assertIn("meaningNow", r["proof"]["correspondence"]["axioms"])
            self.assertIn("requestedNow", r["proof"]["correspondence"]["axioms"])
            if not common:
                self.assertIsNone(checked["decision"])
                self.assertEqual(r["proof"]["correspondence"]["status"], "instance_infeasible")
            else:
                self.assertEqual(checked["decision"], [2,0,0,0, 0,2,0,0, 0,2,0,0])
                self.assertEqual(r["proof"]["point"], r["execution"]["output"]["point"])
                self.assertIn("liftedExit", r["proof"]["decision"]["axioms"])
            execute(ROOT, manifest, [], prove=True, saved=json.loads(json.dumps(r)))
        with self.assertRaisesRegex(Diagnostic, "/compiled/task_ref"):
            execute(ROOT, self.bc, [], saved=reports[0])
        forged = deepcopy(reports[1])
        forged["execution"]["projection"]["decision"][0] = 0
        with self.assertRaisesRegex(Diagnostic, "/execution"):
            execute(ROOT, self.bc, [], saved=forged)

    def test_origin_chain_includes_implicit_constraints_and_out_of_scope_objectives(self):
        indexed = compile_task(ROOT, self.bc).index()
        source = indexed["projection"]
        self.assertEqual(len(source["clauses"]), 12)
        self.assertEqual(source["clauses"]["B/delivery"]["mode"], "complement")
        self.assertEqual(source["clauses"]["B/procurement"]["mode"], "zero_purchase")
        self.assertEqual(source["clauses"]["B/objective"]["mode"], "outside_feasibility")
        self.assertEqual(source["clauses"]["C/deadline"]["units"], dict(shifts="shift", deadlines="shift"))
        self.assertEqual(source["source_units"]["price"], "CNY/piece")
        self.assertEqual(sum(g["status"] == "outside_scope" for g in indexed["goals"]), 2)
        for i in range(8):
            origin = indexed["origin_map"][f"problem/constraints/{i}"]
            self.assertEqual(origin["snapshot"], source["snapshots"][origin["scenario"]]["id"])
            clause = source["clauses"][origin["clause"]]
            self.assertTrue(clause["original_terms"])
            self.assertEqual(clause["rule"]["revision"], "1")
            self.assertEqual(clause["rule"]["key"], self.spec["roles"][clause["role"]])

    def test_frozen_rules_and_units_even_if_candidate_import_is_repinned(self):
        for field, value in [("revision", "2"), ("hardness", "soft"), ("owner", "other"),
                             ("interpretation", "changed"), ("approval", "unconfirmed")]:
            spec = deepcopy(self.spec)
            spec["rules"]["BR04"][field] = value
            self.replace(self.bc, "instance", spec)
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                compile_task(ROOT, self.bc)
        for field in self.spec["units"]:
            spec = deepcopy(self.spec)
            spec["units"][field] = "wrong"
            self.replace(self.bc, "instance", spec)
            with self.subTest(field=field), self.assertRaisesRegex(Diagnostic, "E_UNIT"):
                compile_task(ROOT, self.bc)
        self.ab["units"]["decisions"]["H"] = "hour"
        with self.assertRaisesRegex(Diagnostic, "E_UNIT"):
            compile_task(ROOT, self.ab)

    def test_cannot_erase_redundant_lock_or_scenario(self):
        for mutation in ("lock", "case", "coefficients", "units", "quantifier", "order"):
            candidate = deepcopy(self.model)
            if mutation == "lock":
                candidate["scenarios"][0]["rows"].pop()
            elif mutation == "case":
                candidate["scenarios"].pop()
            elif mutation == "coefficients":
                candidate["scenarios"][1]["rows"][1]["coefficients"][1] = 0
            elif mutation == "units":
                candidate["unit"] = "CNY"
            elif mutation == "quantifier":
                candidate["quantifier"] = "per_scenario"
            else:
                candidate["variables"].reverse()
            self.replace(self.bc, "problem", candidate)
            with self.subTest(mutation=mutation), self.assertRaises(Diagnostic):
                compile_task(ROOT, self.bc)

    def test_case_substitution_and_unapproved_release(self):
        for field, value in [("purpose", "business_optimality"), ("revision", "new"), ("base", "repair1")]:
            m = deepcopy(self.bc)
            m["transforms"][0][field] = value
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                compile_task(ROOT, m)
        for field, value in [("name", "C"), ("capacity", [4, 4]), ("capacity", [-1, 0])]:
            m = deepcopy(self.bc)
            m["transforms"][0]["scenarios"][0][field] = value
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                compile_task(ROOT, m)

    def test_relabel_axes_and_rules_without_changing_compiler(self):
        from dataclasses import asdict
        from core.math import identity
        from library.allocation.data import snapshot
        spec = self.spec
        spec["orders"] = ["alpha", "beta", "gamma"]
        spec["rules"]["R"] = spec["rules"].pop("BR02")
        spec["roles"]["capacity"] = "R"
        m = self.bc
        op = m["transforms"][0]
        rule = snapshot(spec, "base").rules[1]
        op["rules"]["capacity"] = dict(key="R", revision=rule.revision, digest=identity("rule", asdict(rule)))
        op["scenarios"][0]["name"] = "Tuesday"
        m["units"]["decisions"] = {key:"piece" for key in spec["orders"]}
        self.replace(m, "instance", spec)
        self.replace(m, "problem", project(spec, op)[0])
        r = execute(ROOT, m, [])
        self.assertEqual(r["execution"]["projection"]["common"], 1)
        origin = r["compiled"]["projection"]["clauses"]["Tuesday/capacity"]
        self.assertEqual(origin["rule"]["key"], "R")
