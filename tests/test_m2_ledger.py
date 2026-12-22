"""Negative controls for M2 inventory, outcome scope and independent reconstruction."""
from copy import deepcopy
import json
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks import m1, m2_ledger as ledger, trace
from core.math import identity, load
from tests.p7.unweighted import PIN


class LedgerTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = load(ledger.REGISTRY)
        cls.docs = [(ledger.ROOT/"docs"/name).read_text(encoding="utf8")
                    for name in ("implementation-plan.md", "requirements.md")]

    def test_current_plan_keeps_ownership_schedule_and_limits(self):
        plan = ledger.prepare(PIN)
        self.assertEqual((len(plan["layers"]), len(plan["extensions"]), len(plan["steps"])), (9, 7, 7))
        self.assertEqual(set(plan["requirements"]), set(trace.IDS))
        self.assertEqual(set(plan["packages"]), ledger.PACKAGES)
        self.assertEqual(set(plan["safety"]), m1.DUE)
        self.assertEqual({k for k, v in plan["safety"].items() if v["first"] == "M2"},
                         {"S03", "S09", "S10", "S17", "S19", "S20"})
        self.assertEqual(plan["safety"]["S17"]["review"], "paused")
        self.assertFalse(any("guarded_linux" in n for n in plan["tests"]))
        self.assertEqual(set().union(*(layer["safety"] for layer in plan["layers"].values())), m1.DUE)
        self.assertTrue(all(v["limit"] and v["review"] == "open" for v in plan["requirements"].values()))
        self.assertEqual(ledger.scope("P2-01 至 P2-03、P5-01、P6-02"),
                         ["P2-01", "P2-02", "P2-03", "P6-02"])
        with self.assertRaises(trace.Invalid):
            ledger.scope("P2-01 至 P3-03")

    def test_missing_extension_package_polarity_and_changed_rules(self):
        for edit in (lambda r: r["cases"].pop("online"),
                     lambda r: r["layers"]["L1"].remove("P3-02"),
                     lambda r: r["cases"]["paths"].update(negative=r["cases"]["paths"]["positive"]),
                     lambda r: r["cases"]["cover"].update(trust=" "),
                     lambda r: r["cases"]["timing"].update(driver="other"),
                     lambda r: r["cases"]["paths"].update(inputs=["examples/../a.json"])):
            row = deepcopy(self.registry)
            edit(row)
            with self.assertRaises(trace.Invalid):
                ledger.validate(row, *self.docs)
        plan, requirements = self.docs
        with self.assertRaises(trace.Invalid):
            ledger.validate(self.registry, plan.replace("B09 两个相同前缀", "B09"), requirements)

    def test_wrong_module_or_method(self):
        for name in ["tests.guarded_linux.Memory.test_limit", "tests.test_m2.ChangeTests.test_missing"]:
            with self.assertRaises(trace.Invalid):
                ledger.check_methods([name])

    def test_outcomes_are_typed_and_order_sensitive(self):
        result = {"answers":[{"point":[True, 1]}, {"exit":"refuted"}]}
        self.assertTrue(ledger.matches(result, {"answers.1.exit":"refuted"}))
        for target in ({"answers.1.exit":"proved"}, {"answers.2.exit":"refuted"},
                       {"answers.0.point":[1,1]}, {"answers.0.point":[1,True]}, {"missing":None}):
            self.assertFalse(ledger.matches(result, target))

    def test_command_separates_source_and_report_pins(self):
        cases = self.registry["cases"]
        for key, flag in [("changes", "--digest"), ("rolling_pair", "--expect")]:
            args = ledger.command(cases[key], "source", "report", "receipt")
            self.assertEqual(args[args.index(flag)+1], "receipt")
            self.assertIn("source", args)
            self.assertNotIn("receipt", ledger.command(cases[key], "source", "report", None))

    def test_recorded_and_rehashed_is_not_the_expected_result(self):
        case = self.registry["cases"]["rolling_pair"]
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"sample.json"
            report = dict(schema="example", answer="changed")
            path.write_text(json.dumps(report), encoding="utf8")
            result = dict(status="recorded", acceptance="open", digest=identity("example", report),
                          revisions=[dict(exit="proved"), dict(exit="proved", objective=dict(rat=[2,1]))])
            proc = CompletedProcess([], 0, stdout=json.dumps(result).encode())
            with patch.object(ledger.subprocess, "run", return_value=proc):
                observed = ledger.execute_case(case, PIN, path, None)
            self.assertEqual(observed["status"], "failed")
            self.assertEqual(observed["result"]["revisions"][1]["exit"], "proved")

    @staticmethod
    def sample():
        name = "tests.test_m2.ChangeTests.test_removed_best_action"
        case = dict(positive=name, negative="tests.test_m2.ChangeTests.test_visibility", driver="comparisons")
        names = [name, case["negative"]]
        plan = dict(tests=names, version={"build":1}, cases={"change":case}, packages={},
                    layers={"L1":dict(packages=[], cases=["change"])})
        run = dict(schema=m1.RUN, suite="portable", version=plan["version"], ran=2, status="observed",
                   runtime=dict(system="Darwin", machine="arm64", python="test"), tests=dict.fromkeys(names, "passed"),
                   incidents=[], acceptance="open")
        return plan, {"test_m2":run}, {"change":dict(status="observed")}

    def test_unavailable_failure_or_incident_never_scores(self):
        plan, runs, reports = self.sample()
        result = ledger.combine(plan, runs, reports)
        self.assertEqual(result["acceptance"], "open")
        self.assertIsNone(result["gaps"]["L1"]["score"])
        for broken in ((plan, {}, reports), (plan, runs, {})):
            with self.assertRaises(trace.Invalid):
                ledger.combine(*broken)
        for status in ("skipped", "not_run", "failed", "unexpected", "expected_failure", "error"):
            run = runs["test_m2"]
            run["tests"][plan["tests"][0]] = status
            run["status"] = "failed"
            result = ledger.combine(plan, runs, reports)
            self.assertEqual(result["status"], "failed")
            self.assertEqual(result["gaps"]["L1"]["tests"], plan["tests"][:1])
        run["tests"][plan["tests"][0]] = "passed"
        run["incidents"].append("error")
        self.assertEqual(ledger.combine(plan, runs, reports)["failed_modules"], ["test_m2"])

    def test_replay_rejects_stale_plan_tampered_or_missing_file(self):
        plan, runs, reports = self.sample()
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            path = directory/"change.json"
            body = dict(schema="example", value=1)
            path.write_text(json.dumps(body), encoding="utf8")
            reports["change"]["digest"] = identity("example", body)
            saved = ledger.combine(plan, runs, reports)
            (directory/"index.json").write_text(json.dumps(saved), encoding="utf8")
            digest = identity(ledger.SCHEMA, saved)
            self.assertEqual(ledger.restore(plan, directory, digest), saved)
            for stale, pin in [(plan, "0"*64), (dict(plan, version={"build":2}), digest)]:
                with self.assertRaises(trace.Invalid):
                    ledger.restore(stale, directory, pin)
            path.write_text(json.dumps(dict(body, value=True)), encoding="utf8")
            with self.assertRaises(trace.Invalid):
                ledger.restore(plan, directory, digest)
            path.unlink()
            with self.assertRaises(trace.Invalid):
                ledger.restore(plan, directory, digest)

    def test_forged_rehashed_success_cannot_survive_fresh_collection(self):
        plan, runs, reports = self.sample()
        forged = ledger.combine(plan, runs, reports)
        forged["counts"]["passed"] += 1
        with patch.object(ledger, "prepare", return_value=plan), patch.object(
                ledger, "restore", return_value=forged), patch.object(
                ledger, "collect", return_value=(runs, reports)) as rerun, patch("builtins.print"):
            self.assertEqual(ledger.main(["replay", "--directory", ".tools/unused", "--baseline", PIN,
                                          "--expect", identity(ledger.SCHEMA, forged)]), 1)
            rerun.assert_called_once()
