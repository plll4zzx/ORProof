"""R36. A snapshot can invalidate a decision while retaining the original bound."""
from copy import deepcopy
import json
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity
from core.semantics import inspect, lower, read
from core.transition import analyze
from formal import kernel, semantics

EX = Path(__file__).resolve().parents[1]/"examples"
PACK = (EX/"semantics/knapsack.json").read_bytes()
BASE = (EX/"semantics/production.json").read_bytes()
EXPANDED = (EX/"semantics/expanded.json").read_bytes()
AB = (EX/"tasks/periods-ab-model.json").read_bytes()


def edit(raw, *, rhs=None, sense=None, **fields):
    data = read(raw)
    row = data["scenarios"][0]["rows"][0]
    if rhs is not None:
        row["rhs"] = rhs
    if sense is not None:
        row["sense"] = sense
    return json.dumps(dict(data, **fields), separators=(",", ":")).encode()


class SnapshotComparison(TestCase):
    def test_tightening_and_relaxation_keep_different_facts(self):
        result = semantics.certify(EXPANDED, compare_with=BASE)
        self.assertEqual(result["result"]["best"]["value"], 18)
        step = result["transition"]
        self.assertEqual(step["relation"], "tightened")
        self.assertEqual(step["retained"], dict(kind="lower", value=15))
        self.assertEqual(step["recheck"]["point"], [5, 0])
        self.assertEqual(step["recheck"]["violations"][0]["scenario"], "d12")
        self.assertFalse(step["recheck"]["feasible"])
        self.assertEqual(step["prior_status"], dict(status="infeasible"))
        self.assertEqual(step["changed_rules"][0]["status"], "added")
        self.assertIn("retained", result["axioms"])
        self.assertEqual(semantics.certify(EXPANDED, compare_with=BASE, replay=result), result)
        reverse = semantics.certify(BASE, compare_with=EXPANDED)
        step = reverse["transition"]
        self.assertEqual(step["relation"], "relaxed")
        self.assertEqual(step["gained"], [0, 10])
        self.assertIsNone(step["retained"])
        self.assertTrue(step["recheck"]["feasible"])
        self.assertEqual(step["prior_status"], dict(status="dominated", gap=3,
                                                      witness=dict(point=[5, 0], value=15)))
        self.assertEqual(step["changed_rules"][0]["status"], "removed")
        self.assertNotIn("retained", reverse["axioms"])

    def test_maximization_and_same_rule_different_rhs(self):
        result = semantics.certify(edit(PACK, rhs=9), compare_with=PACK)
        step = result["transition"]
        self.assertEqual(step["relation"], "tightened")
        self.assertEqual(step["retained"], dict(kind="upper", value=15))
        self.assertEqual(step["changed_rules"][0]["status"], "changed")
        self.assertFalse(step["recheck"]["feasible"])
        self.assertLess(result["result"]["best"]["value"], 15)
        self.assertEqual(step["release"], "withheld")

    def test_repricing_and_direction_changes(self):
        for change, expected in ((dict(objective=[5, 3]),25), (dict(constant=-20), -5),
                                 (dict(direction="maximize"), 15)):
            result = semantics.certify(edit(BASE, **change), compare_with=BASE)
            step = result["transition"]
            self.assertEqual(step["relation"], "equal")
            self.assertEqual(step["changed_objective"], list(change))
            self.assertEqual(step["recheck"]["new_value"], expected)
            self.assertTrue(step["recheck"]["feasible"])
            self.assertIsNone(step["retained"])

    def test_incomparable_domains_have_two_separating_points(self):
        result = semantics.certify(edit(BASE, sense="le"), compare_with=BASE)
        step = result["transition"]
        self.assertEqual(step["relation"], "incomparable")
        self.assertIsNone(step["retained"])
        x,y = step["lost"]
        self.assertGreater(2*x+y, 10)
        x,y = step["gained"]
        self.assertLess(2*x+y, 10)
        self.assertTrue({"checkedPrior","newToOld","oldToNew"} <= set(result["axioms"]))

    def test_distinct_tied_decision_and_reversed_direction(self):
        tied = semantics.certify(edit(BASE, objective=[0, 0], constant=-8), compare_with=BASE)
        self.assertEqual(tied["result"]["best"], dict(point=[0,10], value=-8))
        step = tied["transition"]
        self.assertEqual(step["recheck"]["point"], [5,0])
        self.assertEqual(step["prior_status"], dict(status="still_optimal"))
        self.assertIsNone(step["retained"])
        result = semantics.certify(edit(BASE, direction="maximize", constant=-100), compare_with=BASE)
        self.assertEqual(result["transition"]["prior_status"],
                         dict(status="dominated", gap=65, witness=dict(point=[10,10], value=-20)))
        for proof in (result, tied):
            self.assertTrue({"priorStatus","host_priorStatus"} <= proof["axioms"].keys())
            self.assertEqual(proof["transition"]["release"], "withheld")

    def test_host_recomputes_status_witness_and_gap(self):
        for forged in (dict(status="still_optimal"), dict(status="infeasible"),
                       dict(status="dominated", gap=2, witness=dict(point=[5,0], value=15)),
                       dict(status="dominated", gap=3, witness=dict(point=[6,0], value=15))):
            prev, step = analyze(EXPANDED, BASE)
            step["prior_status"] = forged
            with patch.object(semantics.snapshots, "analyze", return_value=(prev, step)):
                with self.assertRaisesRegex(Diagnostic, "/transition/prior_status"):
                    semantics.certify(BASE, compare_with=EXPANDED)

    def test_host_rejects_prior_claim_about_old_instead_of_current(self):
        kernel.lake(kernel.ROOT, "build", "ORProof.Transition").check_returncode()
        ir = lower(BASE)
        source,names,target = semantics.generate(BASE, ir, inspect(BASE, ir)["best"],
                                                 comparison=analyze(BASE, BASE))
        wrong = source.replace("priorStatus : Claim sourceNow", "priorStatus : Claim sourceOld")
        self.assertNotEqual(source, wrong)
        self.assertEqual(kernel.audited_module(kernel.ROOT, wrong, names)[0], "accepted")
        with patch.object(semantics, "generate", return_value=(wrong, names, target)):
            with self.assertRaisesRegex(Diagnostic, "ORPROOF_STATEMENT priorStatus"):
                semantics.certify(BASE, compare_with=BASE)

    def test_infeasible_predecessor_and_restored_feasibility(self):
        result = semantics.certify(edit(AB, rhs=1), compare_with=AB, conflict=True)
        self.assertEqual(result["transition"]["retained"], dict(kind="infeasible"))
        self.assertIsNone(result["transition"]["recheck"])
        self.assertEqual(result["transition"]["prior_status"], dict(status="unavailable"))
        self.assertEqual(result["conflict"]["status"], "irreducible")
        impossible = edit(BASE, rhs=99)
        step = semantics.certify(BASE, compare_with=impossible)["transition"]
        self.assertEqual(step["relation"], "relaxed")
        self.assertEqual(step["prior_status"], dict(status="unavailable"))
        self.assertIsNone(step["retained"])

    def test_stale_bytes_and_mixed_predecessors_rejected(self):
        for change in (dict(unit="other"), dict(variables=read(BASE)["variables"][::-1]),
                       dict(guarantee="feasible")):
            with self.assertRaisesRegex(Diagnostic, "/transition"):
                analyze(BASE, edit(BASE, **change))
        with self.assertRaisesRegex(Diagnostic, "/transition"):
            semantics.certify(EXPANDED, compare_with=BASE, prior=BASE)
        report = semantics.certify(BASE, compare_with=BASE)
        with self.assertRaisesRegex(Diagnostic, "/replay"):
            semantics.certify(BASE, compare_with=BASE+b" ", replay=report)
        fake = deepcopy(report)
        fake["transition"]["release"] = "approved"
        del fake["id"]
        fake["id"] = identity("fixed-receipt", fake)
        with self.assertRaisesRegex(Diagnostic, "/replay"):
            semantics.certify(BASE, compare_with=BASE, replay=fake)

    def test_lean_rejects_false_inclusion_bound_direction_and_same_cost_rebinding(self):
        kernel.lake(kernel.ROOT, "build", "ORProof.Transition").check_returncode()
        tied = edit(BASE, objective=[0, 0])
        for now, before, mutate in (
                (BASE, EXPANDED, lambda r: r["prior_status"].update(gap=4)),
                (BASE, EXPANDED, lambda r: r["prior_status"].update(status="still_optimal")),
                (BASE, EXPANDED, lambda r: r.update(gained=None)),
                (EXPANDED, BASE, lambda r: r["retained"].update(kind="upper")),
                (EXPANDED, BASE, lambda r: r["retained"].update(value=16)),
                (EXPANDED, BASE, lambda r: r["recheck"].update(feasible=True)),
                (BASE, BASE, lambda r: r["recheck"].update(point=[0, 3])),
                (tied, tied, lambda r: r["recheck"].update(point=[5, 0]))):
            previous, report = analyze(before, now)
            mutate(report)
            ir = lower(now)
            best = inspect(now, ir)["best"]
            source, names, _ = semantics.generate(now, ir, best, comparison=(previous, report))
            status, _, log = kernel.check_module(kernel.ROOT, source, names)
            self.assertNotEqual(status, "accepted", log)
            self.assertTrue("is false" in log or "type mismatch" in log, log)
