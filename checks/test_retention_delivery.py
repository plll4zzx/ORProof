"""Independent checks for fresh M1 interface probes and the unmerged regression."""
from copy import deepcopy
from unittest import TestCase

from . import retention_candidate as rc, retention_delivery as delivery, retention_regression as regression
from .acceptance import decision, oracle


class InterfaceEvidence(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archived = oracle.read_bundle()
        cls.fresh = oracle.pinned_bundle(rc.BASE/"tasks.zip",rc.BUNDLE)
        cls.saved = decision._read(rc.BASE/"interfaces.json",delivery.INTERFACES)
        cls.current = delivery.stable(cls.saved["observations"])
        with rc.checkout() as (root,_):
            cls.previous = delivery.stable(delivery.observe(root,cls.archived))

    def test_different_report_inputs_must_be_recomputed(self):
        delivery.correspondence(self.previous,self.current,self.archived,self.fresh)
        for key in ("replaced","wrong_contract"):
            new = deepcopy(self.current)
            new["rejections"][key]["input_sha256"] = self.previous["rejections"][key]["input_sha256"]
            with self.subTest(probe=key),self.assertRaisesRegex(ValueError,"probe input"):
                delivery.correspondence(self.previous,new,self.archived,self.fresh)

    def test_diagnostic_or_effect_drift(self):
        for key,value in (("external_calls",1),("writes",1),("path","/"),("exit",0)):
            new = deepcopy(self.current)
            new["rejections"]["wrong_contract"][key] = value
            with self.subTest(key=key),self.assertRaisesRegex(ValueError,"interface results"):
                delivery.correspondence(self.previous,new,self.archived,self.fresh)
        altered = deepcopy(self.saved["observations"])
        altered["rejections"]["stale"]["cpu_ns"] = True
        with self.assertRaises(ValueError):
            delivery.stable(altered)

    def test_privacy_samples_must_be_independent_and_clean(self):
        first = self.saved["privacy"]
        with self.assertRaisesRegex(ValueError,"reused"):
            delivery.diagnostics(first,first)
        new = dict(deepcopy(first),marker_sha256="0"*64)
        delivery.diagnostics(first,new)
        new["cases"]["field"]["stderr"] = True
        with self.assertRaisesRegex(ValueError,"redaction"):
            delivery.diagnostics(first,new)


class RegressionEvidence(TestCase):
    @classmethod
    def setUpClass(cls):
        with rc.checkout() as (root,_):
            cls.inventory = regression.discovery(root)

    def test_retry_scope(self):
        data = decision._read(rc.BASE/"retry.json",regression.RETRY)
        self.assertEqual(regression.retry(self.inventory,data),75)
        for change in ("replaced","incomplete","version","extra"):
            new = deepcopy(data)
            row = new["modules"]["tests.test_recheck"]
            if change=="replaced":
                row["passed"][0] = row["passed"][1]
            elif change=="incomplete":
                row["passed"].pop()
            elif change=="version":
                new["version"]["baseline"] = rc.migration.PINS[rc.migration.CLIENT_FIX]
            else:
                new["modules"]["tests.test_branch_bound"] = row
            with self.subTest(change=change),self.assertRaises(ValueError):
                regression.retry(self.inventory,new)

    def test_failed_run_remains_failed(self):
        result = regression.review()
        self.assertEqual((result["status"],result["acceptance"],result["audit"]["outcome"]),
                         ("failed","open","aborted"))
        self.assertEqual(result["summary"]["discovered"],902)
        self.assertEqual(result["summary"]["missing"],47)
        self.assertEqual(result["summary"]["also_passed_on_linux"],39)
        self.assertEqual(result["summary"]["other_missing"],8)

    def test_deleted_event_or_substituted_runner(self):
        events = decision._read(rc.BASE/"regression.json",regression.SUMMARY)["events"]
        with self.assertRaises(regression.audit_log.Invalid):
            regression.check_log(events[:-1],regression.HEAD)
        events[0]["binding"]["runner"] = "0"*64
        with self.assertRaises(regression.audit_log.Invalid):
            regression.check_log(events,regression.HEAD)

    def test_no_merging_or_omitting_failure(self):
        saved = decision._read(rc.BASE/"regression.json",regression.SUMMARY)
        events = saved["events"]
        for change in ("merged","ignored","status","binding","renamed"):
            data = deepcopy(saved)
            if change=="merged":
                data["suites"]["main"][1] += 39
            elif change=="ignored":
                data["missing"].pop("tests.test_repair")
            elif change=="status":
                data["status"] = "passed"
            elif change=="binding":
                data["differences"]["prefix"] = []
            else:
                data["missing"]["tests.test_repair"][0] = "tests.unrelated"
            with self.subTest(change=change),self.assertRaises(ValueError):
                regression.verify_summary(data,self.inventory,events)
