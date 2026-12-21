"""Real frozen transcripts plus synthetic, temporary policy fixtures. No live approvals."""
from contextlib import nullcontext, redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from . import __main__ as cli, agent_checks, candidate, decision, interfaces, migration, oracle, privacy, probes, replay


class Acceptance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        checkout = candidate.checkout()
        cls.root = checkout.__enter__()
        cls.addClassCleanup(checkout.__exit__, None, None, None)
        cls.source = candidate.inspect_candidate(cls.root)
        cls.bundle = oracle.read_bundle()
        cls.tasks = oracle.verify_tasks(cls.root, cls.bundle)
        cls.observations = interfaces.check(cls.root, cls.bundle)
        cls.observations["legacy"] = interfaces.compatibility(cls.root)
        cls.observations["rejections"] = probes.run(cls.root, cls.bundle)
        cls.observations["agent"] = agent_checks.run(cls.root)

    def decide(self, source, tasks, review=None):
        return decision.decide(source, tasks, review, observations=self.observations)

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.sheet = decision.template(self.source)
        self.raw = b"test only"
        self.pin = decision.digest(self.raw)
        (self.base/"fixture").write_bytes(self.raw)

    def review(self, sheet=None):
        data = json.dumps(sheet or self.sheet).encode()
        path = self.base/"sheet.json"
        path.write_bytes(data)
        return path, decision.digest(data)

    def check(self):
        return self.decide(self.source, self.tasks, self.review())

    def item(self, kind, status="PASSED"):
        labels = ("positive","negative","independent")
        if kind == "layer":
            labels = decision.LEVELS[:4]
        if kind == "safety":
            labels += ("applicability","effects")
        if status == "NOT_APPLICABLE":
            labels = ("applicability",)
        item = dict(status=status, reason="test", reviewer="fixture", scope="unit test", trust="fixture",
                    artifacts=[dict(file="fixture", sha256=self.pin)], observations={})
        if kind == "safety":
            item["security"] = dict.fromkeys(decision.SECURITY, "fixture")
        for name in labels:
            value = "disabled" if status == "NOT_APPLICABLE" else "ok"
            record = dict(command="test", input="fixture", expected=value, actual=value, artifact=self.pin)
            if kind == "safety" and name != "applicability":
                record.update(writes="0", external_calls="0", cost="0")
            item["observations"][name] = record
        return item

    def test_candidate_scope(self):
        result = self.decide(self.source, self.tasks)
        self.assertEqual(result["tests"], {"passed":137})
        self.assertEqual(len(result["items"]), 140)
        self.assertEqual(result["status"], "FAILED")
        self.assertEqual(result["counts"], {"PENDING":136, "PASSED":3, "FAILED":1})
        for key in ("D01","D02","D03"):
            self.assertEqual(result["items"][key]["status"], "PASSED")
        self.assertEqual(result["items"]["D04"]["status"], "PENDING")
        self.assertIsNone(result["items"]["L01"]["score"])
        self.assertEqual(result["safety"], {"PENDING":34, "FAILED":1})
        self.assertEqual(result["items"]["S24"]["status"], "FAILED")
        self.assertEqual(result["agent"]["leaks"], dict(diagnostic=True, history=True, explain=True, journal=False))
        self.assertEqual(sum(t["points"] for t in self.tasks.values()), 2080)
        self.assertEqual(self.tasks["schedule-longest"]["status"], "refuted")
        self.assertEqual([self.tasks["periods-"+s]["common"] for s in ("ab","bc")], [0,1])

    def test_observed_rejections(self):
        results = self.observations["rejections"]
        self.assertEqual(len(results), 8)
        self.assertTrue(all(row["writes"] == row["external_calls"] == 0 for row in results.values()))

    def test_repaired_policy_requires_fresh_evidence_even_with_external_pass(self):
        # Policy fixture only. A real report obtains source and observations from a fresh checkout.
        source = dict(self.source, commit=migration.REPAIRED)
        sheet = decision.template(source)
        for key in ("D02","D03"):
            sheet["items"][key] = self.item("delivery")
        prior = self.review(sheet)
        with self.assertRaisesRegex(ValueError,"missing task privacy"):
            self.decide(source, self.tasks, prior)
        changed = deepcopy(self.observations)
        changed["task_privacy"] = dict(marker_sha256="a"*64, cases={
            k:dict(stdout=False,stderr=False,exit=v[0],matches=True,report=False) for k,v in privacy.CASES.items()})
        verdict = decision.decide(source, self.tasks, prior, observations=changed)
        for key in ("D02","D03"):
            self.assertEqual(verdict["items"][key]["status"],"PENDING")
        self.assertEqual(verdict["items"]["S24"]["status"],"FAILED")
        source["task_runs"] = "1"*64
        with self.assertRaisesRegex(ValueError,"obsolete"):
            decision.decide(source, self.tasks, prior, observations=changed)
        changed["agent"]["remaining_submissions"][-1] = 1
        invalid = decision.decide(source, self.tasks, observations=changed)
        self.assertEqual(invalid["items"]["S15"]["status"],"FAILED")
        self.assertEqual(invalid["items"]["S11"]["status"],"PASSED")
        source = dict(self.source, commit=migration.TASK_FIX)
        sheet = decision.template(source)
        sheet["items"]["S24"] = self.item("safety")
        changed["agent"]["leaks"] = dict.fromkeys(changed["agent"]["leaks"], False)
        changed["task_privacy"]["cases"]["option"]["stderr"] = True
        verdict = decision.decide(source, self.tasks, self.review(sheet), observations=changed)
        self.assertEqual(verdict["items"]["S24"]["status"], "FAILED")
        self.assertEqual(verdict["items"]["S24"]["evidence"], "task_privacy")
        self.assertEqual(verdict["items"]["D02"]["status"], "PENDING")
        self.assertEqual(verdict["items"]["D03"]["status"], "PENDING")
        changed["task_privacy"]["cases"]["option"]["stderr"] = False
        rows,pin = replay.transcript(candidate.EVIDENCE/"495e294/tasks.zip",migration.TASK_FIX)
        source["task_runs"] = pin
        with self.assertRaisesRegex(ValueError,"changed task results"):
            decision.decide(source,self.tasks,observations=changed)
        current = oracle.verify_tasks(self.root,rows)
        verdict = decision.decide(source,current,observations=changed)
        self.assertEqual(verdict["items"]["D02"]["status"],"PASSED")
        self.assertEqual(verdict["items"]["D03"]["status"],"PASSED")
        self.assertEqual(verdict["items"]["S24"]["status"],"FAILED")
        self.assertIn("test_p0033",verdict["items"]["S24"]["counterexample"])

    def test_modified_receipt_and_incomplete_tasks(self):
        rows = deepcopy(self.bundle)
        rows["pack"]["proof"]["status"] = "refuted"
        with self.assertRaisesRegex(ValueError, "pack/digest"):
            oracle.verify_tasks(self.root, rows)
        with self.assertRaisesRegex(ValueError, "task results"):
            self.decide(self.source, {})

    def test_observation_is_bound_to_the_expected_diagnostic_and_scope(self):
        for section in ("legacy", "scopes", "aliases", "rejections"):
            with self.subTest(section=section), self.assertRaisesRegex(ValueError, "interface results"):
                broken = deepcopy(self.observations)
                if section == "legacy":
                    broken[section].pop()
                elif section == "rejections":
                    broken[section]["wrong_contract"]["writes"] = 1
                else:
                    broken[section].popitem()
                decision.decide(self.source, self.tasks, observations=broken)

    def test_missing_goal_origin_and_false_transfer(self):
        rows = deepcopy(self.bundle)
        index = rows["schedule-index"]
        del index["origin_map"][index["goal_refs"][0]]
        with self.assertRaisesRegex(ValueError, "origins"):
            oracle.verify_tasks(self.root, rows)
        rows = deepcopy(self.bundle)
        rows["transfer"]["unchanged_feasible"] = True
        with self.assertRaisesRegex(ValueError, "paired control"):
            oracle.verify_tasks(self.root, rows)

    def test_external_pins_and_scope(self):
        path, pin = self.review()
        path.write_bytes(path.read_bytes()+b" ")
        with self.assertRaisesRegex(ValueError, "changed evidence"):
            self.decide(self.source, self.tasks, (path,pin))
        self.sheet["binding"]["commit"] = "other"
        with self.assertRaisesRegex(ValueError, "obsolete"):
            self.check()
        with self.assertRaisesRegex(ValueError, "both"):
            candidate.inspect_candidate(self.root, (path,pin))

    def test_duplicate_and_missing_keys(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            decision._unique([("S01",1),("S01",2)])
        del self.sheet["items"]["S35"]
        with self.assertRaisesRegex(ValueError, "completeness"):
            self.check()

    def test_cannot_exclude_due_items_or_enabled_feature(self):
        for key in ("S01","R01","Q07","P1-01","S03"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                kind = decision.inventory(self.source)[key]["kind"]
                item = self.item(kind, "NOT_APPLICABLE")
                if key == "S03":
                    item["observations"]["applicability"].update(expected="active",actual="active")
                self.sheet["items"][key] = item
                self.check()
            self.sheet = decision.template(self.source)

    def test_effects_and_mismatched_result(self):
        for column in ("writes","external_calls","cost","expected"):
            item = self.item("safety")
            evidence = item["observations"]["negative"]
            if column == "expected":
                evidence["expected"] = "wrong"
            else:
                del evidence[column]
            self.sheet["items"]["S01"] = item
            with self.assertRaises(ValueError):
                self.check()

    def test_level_skipping_and_double_credit(self):
        item = self.item("layer")
        self.sheet["items"]["L01"] = item
        item["observations"]["additional"] = item["observations"]["positive"]
        with self.assertRaisesRegex(ValueError, "duplicate transfer"):
            self.check()
        del item["observations"]["negative"]
        with self.assertRaisesRegex(ValueError, "levels"):
            self.check()

    def test_tampered_artifact_and_escape(self):
        item = self.item("delivery")
        self.sheet["items"]["D01"] = item
        (self.base/"fixture").write_bytes(b"modified")
        with self.assertRaisesRegex(ValueError, "artifact"):
            self.check()
        item["artifacts"][0]["file"] = "../fixture"
        with self.assertRaisesRegex(ValueError, "relative"):
            self.check()

    def test_explicit_failure_is_not_overwritten(self):
        self.sheet["items"]["D02"] = self.item("delivery", "FAILED")
        self.assertEqual(self.check()["status"], "FAILED")
        self.sheet["items"]["D02"] = self.item("delivery", "INVALIDATED")
        self.assertEqual(self.check()["items"]["D02"]["status"], "INVALIDATED")

    def test_policy_only_synthetic_scope(self):
        source = dict(self.source, commit="synthetic", regression={"fixture":True})
        sheet = decision.template(source)
        for key, rule in decision.inventory(source).items():
            sheet["items"][key] = self.item(rule["kind"], "PASSED" if rule["mandatory"] else "NOT_APPLICABLE")
        blocked = self.decide(source, self.tasks, self.review(sheet))
        self.assertEqual(blocked["items"]["S24"]["status"], "FAILED")
        clean = deepcopy(self.observations)
        clean["agent"]["leaks"] = dict.fromkeys(clean["agent"]["leaks"], False)
        result = decision.decide(source, self.tasks, self.review(sheet), observations=clean)
        self.assertEqual(result["status"], "PASSED")
        self.assertEqual(result["safety"], {"PASSED":17, "NOT_APPLICABLE":18})
        self.assertEqual(result["items"]["L01"]["score"], 4)
        del sheet["items"]["L01"]["observations"]["independent"]
        sheet["items"]["L01"]["status"] = "FAILED"
        result = decision.decide(source, self.tasks, self.review(sheet), observations=clean)
        self.assertEqual(result["status"], "FAILED")
        self.assertEqual(result["items"]["L01"]["score"], 3)

    def test_pending_release_does_not_write(self):
        dest = self.base/"release.json"
        with patch.object(cli, "checkout", return_value=nullcontext(self.root)), \
                patch.object(cli, "inspect_candidate", return_value=self.source), \
                patch.object(interfaces, "check", return_value=dict(self.observations)), \
                patch.object(interfaces, "compatibility", return_value=self.observations["legacy"]), \
                patch.object(agent_checks, "run", return_value=self.observations["agent"]), \
                patch.object(cli, "probe", return_value=self.observations["rejections"]), redirect_stdout(StringIO()):
            self.assertEqual(cli.main(["release","M1","--output",str(dest)]), 2)
            self.assertFalse(dest.exists())
            self.assertEqual(cli.main(["verify","M1","--output",str(dest)]), 1)
            before = dest.read_bytes()
            self.assertEqual(cli.main(["inspect","M1","--template","--output",str(dest)]), 2)
            self.assertEqual(dest.read_bytes(), before)
