"""R45. Original statements, typed rows, concrete program, actual schedule and current scope."""
from copy import deepcopy
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.delivery_link import check_delivery, preflight, subject
from core.intent import REVIEW
from core.math import Diagnostic, identity, load
from frontends.delivery_review import SCHEMA, review
from frontends.intent_review import sources
from frontends.task import compile_task

ROOT = Path(__file__).resolve().parents[1]
TASK = load(ROOT/"examples/tasks/periods-bc.json")
BOOK = load(ROOT/"examples/production/periods-bc-review.json")
SUB = load(ROOT/"examples/production/periods-bc-submission.json")
PIN = "d83aa93929ed0216bc4316ef8c94732cd5cd997e875f45bd00671d07cfa94b6d"
TEXT = sources(ROOT/"docs/legacy/p5/production-case.md", "Table 1-1-1")


class HostReview(TestCase):
    def test_current_decision_roles_before_execution(self):
        for key, value, code in (("purpose","cost_only","E_OBJECTIVE"),
                                 ("quantifier","forall_exists","E_SCOPE"),
                                 ("subject","old","E_BINDING"),
                                 ("decision",[[False, 1, 0, 0]]*3,"E_SHAPE"),
                                 ("snapshots",dict(SUB["snapshots"], B="old"),"E_STALE"),
                                 ("axes",dict(SUB["axes"], orders=["H","C","B"]),"E_PARAMETER_MAP")):
            with self.subTest(key=key), patch("frontends.delivery_review.execute",side_effect=AssertionError):
                with self.assertRaisesRegex(Diagnostic, code):
                    review(ROOT, TASK, TEXT, BOOK, PIN, dict(SUB, **{key:value}))

    def test_missing_clause_or_joint_reinterpretation(self):
        with patch("frontends.delivery_review.execute",side_effect=AssertionError):
            changed = deepcopy(TEXT)
            changed["BR03"]["statement"] += " revised"
            with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                review(ROOT, TASK, changed, BOOK, PIN, SUB)
            for field in ("owner", "clause"):
                book = deepcopy(BOOK)
                book["decisions"]["C/deadline"][field] = "wrong"
                with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
                    review(ROOT, TASK, TEXT, book, identity(REVIEW,book), SUB)
            book = deepcopy(BOOK)
            del book["decisions"]["C/lock"]
            with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
                review(ROOT, TASK, TEXT, book, identity(REVIEW,book), SUB)
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                review(ROOT, TASK, TEXT, book, PIN, SUB)

    def test_declined_rule_is_never_approved_by_a_proof(self):
        scope = subject(compile_task(ROOT, TASK), TEXT)
        book = deepcopy(BOOK)
        book["decisions"]["C/lock"]["status"] = "declined"
        status = preflight(scope, book, identity(REVIEW,book), SUB)
        self.assertEqual(status["declined"], ["C/lock"])
        self.assertEqual(status["release"], "withheld")
        self.assertEqual(status["authority"], "unverified")


class DeliveryProof(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = review(ROOT, TASK, TEXT, BOOK, PIN, SUB)

    def test_all_scenarios_and_original_return(self):
        result = self.result
        self.assertEqual(result["review"]["pending"], ["B/procurement","C/procurement"])
        self.assertEqual(result["review"]["excluded"], ["B/objective","C/objective"])
        self.assertEqual(len(result["scope"]["rules"]), 12)
        self.assertEqual(result["correspondence"]["projected_rows"], 8)
        self.assertEqual(result["correspondence"]["business_optimality"], "open")
        self.assertEqual(result["run"]["proof"]["original"]["decision"], sum(SUB["decision"], []))
        self.assertEqual(result["release"], "withheld")
        self.assertEqual(review(ROOT, TASK, TEXT, BOOK, PIN, SUB, saved=result, pin=result["id"]), result)

    def test_empty_exit_requires_infeasibility_proof(self):
        task = load(ROOT/"examples/tasks/periods-ab.json")
        scope = subject(compile_task(ROOT, task), TEXT)
        decisions = {k:dict(owner=v["rule"]["owner"], clause=v["id"], status="pending")
                     for k,v in scope["rules"].items()}
        book = dict(BOOK, subject=scope["id"], decisions=decisions)
        submission = dict(SUB, subject=scope["id"], snapshots=scope["snapshots"], decision=None)
        result = review(ROOT, task, TEXT, book, identity(REVIEW, book), submission)
        self.assertEqual(result["correspondence"]["result"], "no_common_decision")
        self.assertEqual(result["review"]["pending"], sorted(decisions))
        with self.assertRaisesRegex(Diagnostic, "E_DECISION"):
            check_delivery(scope, dict(submission, decision=SUB["decision"]), result["run"])
        result["run"]["proof"]["original"]["conclusion"] = "common_witness"
        with self.assertRaisesRegex(Diagnostic, "E_DECISION"):
            check_delivery(scope, submission, result["run"])

    def test_equal_cost_cannot_replace_decision(self):
        scope = self.result["scope"]
        candidate = deepcopy(SUB)
        candidate["decision"][1] = [1,1,0,0]
        original = compile_task(ROOT, TASK).projection.roots["C"]
        scores = [original.evaluate(dict(x=sum(v["decision"], []))) for v in (SUB, candidate)]
        self.assertTrue(all(s["feasible"] for s in scores))
        self.assertEqual(scores[0]["score"][0], scores[1]["score"][0])
        for matrix, code in ((candidate["decision"],"E_DECISION"), (None,"E_DECISION"),
                             ([[True,1,0,0]]*3,"E_SHAPE")):
            with self.assertRaisesRegex(Diagnostic, code):
                check_delivery(scope, dict(SUB, decision=matrix), self.result["run"])

    def test_equal_term_in_different_scenario_and_missing_row(self):
        for remove in (True,False):
            broken = deepcopy(self.result["run"])
            clauses = broken["proof"]["correspondence"]["clauses"]
            self.assertEqual(clauses[2]["term"], clauses[6]["term"])
            if remove:
                clauses.pop(2)
            else:
                broken["compiled"]["origin_map"]["problem/constraints/2"]["clause"] = "C/deadline"
            with self.assertRaisesRegex(Diagnostic, "E_TRACE"):
                check_delivery(self.result["scope"], SUB, broken)

    def test_rehashed_downstream_evidence_rebuilt_from_original_program(self):
        saved = deepcopy(self.result)
        saved["run"]["execution"]["projection"]["decision"][0] = 0
        del saved["id"]
        saved["id"] = identity(SCHEMA, saved)
        with self.assertRaisesRegex(Diagnostic, "/execution"):
            review(ROOT, TASK, TEXT, BOOK, PIN, SUB, saved=saved, pin=saved["id"])
