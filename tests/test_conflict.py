"""Irreducibility, not minimum cardinality or authority to change the original."""
from copy import deepcopy
from itertools import combinations, product
import json
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.conflict import diagnose, verify
from core.math import Diagnostic, identity
from core.semantics import lower, read
from formal import kernel, semantics

TASKS = Path(__file__).resolve().parents[1]/"examples/tasks"
AB = (TASKS/"periods-ab-model.json").read_bytes()
BC = (TASKS/"periods-bc-model.json").read_bytes()


def encode(data):
    return json.dumps(data, separators=(",", ":")).encode()


def model():
    data = read(AB)
    data.update(variables=[dict(name=k, lo=-1, hi=1) for k in "yx"], objective=[0, 1], direction="maximize")
    rows = [dict(rule=k, coefficients=c, sense=s, rhs=b) for k, c, s, b in (
        ("first", [1, 0], "ge", 1), ("second", [0, 1], "ge", 1),
        ("total", [1, 1], "le", 1), ("later", [0, 1], "ge", 2))]
    data["scenarios"] = [dict(name="range", rows=rows)]
    return data


def accepts(point, rows):
    for r in rows:
        lhs = sum(c*x for c,x in zip(r["coefficients"], point))
        if not (lhs <= r["rhs"] if r["sense"] == "le" else lhs >= r["rhs"]):
            return False
    return True


class Diagnosis(TestCase):
    def test_proper_subsets_and_smaller_conflict_elsewhere(self):
        data = model()
        raw = encode(data)
        report = diagnose(raw)
        verify(lower(raw), report, None)
        rows = data["scenarios"][0]["rows"]
        self.assertEqual([r["rule"] for r in report["members"]], ["first", "second", "total"])
        domain = list(product(range(-1, 2), repeat=2))
        self.assertFalse(any(accepts(x, rows[:3]) for x in domain))
        self.assertFalse(any(accepts(x, rows[3:]) for x in domain))
        for k in range(3):
            for subset in combinations(rows[:3], k):
                self.assertTrue(any(accepts(x, subset) for x in domain))
        self.assertEqual((report["minimum_cardinality"], report["repair_cost"]), ("open", "open"))
        self.assertEqual(report["authorization"], "none")

    def test_duplicate_rule_names_across_scenarios_and_singleton(self):
        data = model()
        row = data["scenarios"][0]["rows"][0]
        data["scenarios"] = [dict(name="before", rows=[row]),
                             dict(name="after", rows=[dict(row, sense="le", rhs=0)])]
        report = diagnose(encode(data))
        self.assertEqual([(r["scenario"],r["rule"]) for r in report["members"]],
                         [("before","first"), ("after","first")])
        verify(lower(encode(data)), report, None)
        data["scenarios"][0]["rows"] = [dict(row, rhs=2)]
        self.assertEqual(len(diagnose(encode(data))["members"]), 1)

    def test_invalid_data_never_interpreted_as_conflict(self):
        data = model()
        data["scenarios"][0]["rows"][0]["coefficients"].pop()
        with self.assertRaises(Diagnostic):
            diagnose(encode(data))
        data = model()
        data["variables"][0]["hi"] = 4096
        with self.assertRaises(Diagnostic):
            diagnose(encode(data))

    def test_independent_ir_coverage_and_deletion_check(self):
        ir = lower(AB)
        for edit in (dict(source="/scenarios/0/rows/0"), dict(point=[1, 1, 1]),
                     dict(point=[0, 0]), dict(point=[-1, 1, 1]), dict(scenario="B")):
            report = diagnose(AB)
            report["members"][0].update(edit)
            with self.assertRaises(Diagnostic):
                verify(ir, report, None)


class ConflictKernel(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt = semantics.certify(AB, conflict=True)

    def test_original_infeasibility_and_irreducibility(self):
        receipt = self.receipt
        self.assertEqual(receipt["status"], "instance_infeasible")
        self.assertEqual(receipt["conflict"]["domain"], 27)
        self.assertEqual([r["source"] for r in receipt["conflict"]["members"]],
                         ["/scenarios/0/rows/1", "/scenarios/1/rows/0"])
        self.assertIn("conflictNow", receipt["axioms"])
        self.assertIn("originalNow", receipt["axioms"])
        self.assertEqual(receipt["trust"]["release"], "withheld")
        self.assertEqual(semantics.certify(AB, conflict=True, replay=receipt), receipt)
        positive = semantics.certify(BC, conflict=True)
        self.assertEqual(positive["conflict"], dict(status="feasible"))
        self.assertNotIn("conflictNow", positive["axioms"])

    def test_lean_rejects_forged_subsystem_bypassing_host(self):
        for edit in (lambda rows: rows.pop(), lambda rows: rows.append(rows[0]),
                     lambda rows: rows[0].update(rule="missing"), lambda rows: rows[0].update(point=[1,1,1])):
            bad = diagnose(AB)
            edit(bad["members"])
            source, names, _ = semantics.generate(AB, lower(AB), None, conflict=bad)
            status, axioms, log = kernel.check_module(kernel.ROOT, source, names)
            # A false kernel decision causes Lean to recover with sorryAx.
            # audit_result prioritizes this forbidden dependency over lean_error.
            self.assertEqual(status, "forbidden_axiom", log)
            self.assertIn("sorryAx", axioms["conflictNow"])
            self.assertNotIn("sorryAx", axioms["originalNow"])
            self.assertIn("tactic 'decide' proved that the proposition", log)
            self.assertIn("is false", log)

    def test_reidentified_claim_and_stale_task_fail(self):
        fake = deepcopy(self.receipt)
        fake["conflict"]["minimum_cardinality"] = "proved"
        del fake["id"]
        fake["id"] = identity("fixed-receipt", fake)
        for report, raw in ((fake, AB), (self.receipt, AB+b"\n")):
            with self.assertRaisesRegex(Diagnostic, "/replay"):
                semantics.certify(raw, conflict=True, replay=report)
        with patch.object(kernel, "audited_module", return_value=("unknown", {}, "incomplete")):
            with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                semantics.certify(AB, conflict=True)
