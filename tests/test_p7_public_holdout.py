"""Guard the frozen public split and comparison policy."""
from copy import deepcopy
from unittest import TestCase

from tests.p7.dispatch_search import (GROUPS, POLICY, bound_proof, choose, measure, program_space,
                                      propose, score, verify_selection)
from tests.p7.evidence import Mismatch, read_report
from tests.p7.jobs import J, MANIFEST, load, read_fixture
from tests.p7.jsp_holdout import (RECEIPTS, SELECTION, check_split, normalized, open_cases, paired)


class PublicHoldout(TestCase):
    def test_training_split_guard_and_renamed_inputs(self):
        data = read_fixture(MANIFEST["instances"][0])
        permuted = deepcopy(data)
        for key in ("device", "duration"):
            seq = data[key]
            m = data["machines"]
            permuted[key] = seq[m:]+seq[:m]
        self.assertEqual(normalized(data), normalized(permuted))
        with self.assertRaises(Mismatch):
            check_split([("dev", "a", data)], [("new", "b", permuted)])
        with self.assertRaises(Mismatch):
            check_split([("dev", "a", data)], [("new", "a", read_fixture(MANIFEST["instances"][1]))])
        manifest = load(J/"holdout.json")
        self.assertEqual([k for k,_,_ in open_cases(manifest)], POLICY["evaluation"])
        manifest["instances"].reverse()
        with self.assertRaises(Mismatch):
            open_cases(manifest)

    def test_frozen_selection_and_counters(self):
        receipt = read_report(RECEIPTS/"jsp-selection.json")[0]
        verified = verify_selection(receipt, SELECTION)
        self.assertEqual(set(verified), set(GROUPS))
        results = receipt["selection"]["groups"]
        for group in GROUPS:
            item = results[group]
            self.assertEqual(item["reused"], 0 if group == "without_reuse" else 18)
            self.assertEqual(len(item["trials"]), 4)
            self.assertTrue(all(len(t["attempts"]) == 6 for t in item["trials"]))
            self.assertEqual(item["selected"], choose(item["trials"]))
        for group in ("without_retrieval", "without_reuse"):
            self.assertEqual(results[group]["trials"], results["open"]["trials"])
        results["template"]["trials"].pop()
        with self.assertRaisesRegex(Mismatch, "selection"):
            verify_selection(receipt, SELECTION)

    def test_structural_patch_and_workload_scope(self):
        space = program_space()
        fixed, adaptive = propose(space, 2, 2), propose(space, 2, 0)
        self.assertNotEqual(fixed.id, adaptive.id)
        self.assertEqual(adaptive.parts["policy"][1][0], "if")
        data = read_fixture(MANIFEST["instances"][0])
        retrieved, manual = bound_proof(data, True), bound_proof(data, False)
        # The rational 2/1 and literal 2 have different serialized witness identities.
        for key in ("weights", "scale", "rows", "bound"):
            self.assertEqual(retrieved["checked"][key], manual["checked"][key])
        self.assertNotEqual(retrieved["checked"]["certificate"], manual["checked"]["certificate"])
        self.assertNotEqual(retrieved["generator"], manual["generator"])
        result = measure(data, adaptive.program, retrieved)
        self.assertEqual(result["family"], "open")
        with self.assertRaisesRegex(Mismatch, "stale"):
            measure(data, adaptive.program, dict(retrieved, instance="wrong"))
        self.assertIsNone(choose([dict(score=score(dict(timeout=dict(
            status="incomplete", counts=dict(reads=12)))))]))

    def test_pairing_keeps_failures_and_reports_worst_regression(self):
        def success(n):
            return dict(status="within_bound", makespan=n, counts=dict(reads=1))
        fail = dict(status="incomplete")
        a = dict(a=success(10), b=success(10), c=fail, d=success(20), e=fail)
        b = dict(a=success(5), b=success(12), c=success(3), d=fail, e=fail)
        result = paired(a, b)
        self.assertEqual(result["control_only"], ["d"])
        self.assertEqual(result["candidate_only"], ["c"])
        self.assertEqual(result["neither"], ["e"])
        self.assertEqual((result["result"], result["sum_delta"], result["maximum_degradation"]),
                         ("better", -3, 2))
        empty = paired(dict(a=fail), dict(a=fail))
        self.assertIsNone(empty["sum_delta"])
        self.assertEqual(empty["result"], "no_common_success")
        with self.assertRaises(Mismatch):
            paired(a, {"a":fail})
