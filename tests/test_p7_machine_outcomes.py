"""Offline ledger tests. No isolation or human/Agent performance claim."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from tests.p7 import machine_outcomes as report, machine_study as study, machine_trial as trial
from tests.p7.machine_controls import study_cases


class Outcomes(TestCase):
    def test_distinguish_changes_and_missing_pairs(self):
        baseline = dict(program="p",trace="t",status="invalid_witness",upper=5)
        fixed = dict(baseline,status="accepted")
        improved = dict(fixed,program="q",trace="u",upper=2)
        self.assertTrue(report.metrics(fixed,baseline)["proof_repaired"])
        self.assertFalse(report.metrics(fixed,baseline)["decision_improved"])
        self.assertTrue(report.metrics(improved,baseline)["decision_improved"])
        self.assertFalse(report.metrics(dict(improved,upper=5),baseline)["decision_improved"])
        self.assertEqual(report.contrast(dict(final=improved),dict(final=fixed)),
                         dict(proof="tie",upper="win"))
        self.assertEqual(report.contrast(dict(final=baseline),dict(final=fixed)),
                         dict(proof="loss",upper="tie"))
        self.assertEqual(report.contrast(dict(final=improved),dict(final=dict(baseline,upper=None))),
                         dict(proof="win",upper="unpaired"))
        for state in ("in_progress","over_budget","execution_failed","not_submitted"):
            result = report.contrast(dict(final=None,state=state),dict(final=fixed,state="passed"))
            self.assertEqual((result["proof"],result["upper"]),("unpaired","unpaired"))

    def test_no_unlisted_or_cross_plan_result(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            plan = root/"plan.json"
            trial.write(plan,trial.encoded(dict(packets={"x":"p"})))
            pin = report.session.digest(plan)
            sessions = root/"sessions"
            sessions.mkdir()
            with patch.object(report,"review",return_value=dict(controls=[])):
                for index in (dict(plan="other",heads={}),dict(plan=pin,heads={"y":"x"}),
                              dict(plan=pin,heads={"x":"x"})):
                    with self.assertRaises(ValueError):
                        report.cohort(root,pin,index,sessions,root/"out")
                tmpdir = sessions/"x"/"0"
                tmpdir.mkdir(parents=True)
                (tmpdir/"entry.json").write_text("{}",encoding="utf8")
                with self.assertRaisesRegex(ValueError,"unlisted"):
                    report.cohort(root,pin,dict(plan=pin,heads={}),sessions,root/"out")

    def test_developer_reference_with_synthetic_usage_and_real_replays(self):
        _,raw,ref = next(t for t in study_cases() if t[0]=="choose2")
        doc = study.packet(study.frozen(),raw,17,"A",ref)
        usage = dict(tokens=1,threads=1,seconds=1,peak_bytes=1,tool_calls=0)
        entry = dict(submission=dict(candidate=ref,rationale="Known reference, ledger test only."),
                     usage=usage)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            trial.write(root/"packet.json",trial.encoded(doc))
            pin = trial.digest(doc)
            receipt = report.session.advance(root/"packet.json",pin,pin,root/"s",entry)
            self.assertEqual(receipt["state"],"passed")
            with self.assertRaisesRegex(ValueError,"head"):
                report.inspect_session(root/"s",pin,doc,pin,root/"old",None)
            row = report.inspect_session(root/"s",receipt["head"],doc,pin,root/"audit",None)
            self.assertEqual(row["state"],"passed")
            self.assertEqual((row["final"]["upper"],row["final"]["lower"]),(1,1))
            self.assertTrue((root/"audit"/"0"/"optimal"/"audit.log").is_file())
            bad = root/"s"/"0"/"run"/"0"/"feedback.json"
            bad.write_text("{}",encoding="utf8")
            with self.assertRaisesRegex(ValueError,"altered"):
                report.inspect_session(root/"s",receipt["head"],doc,pin,root/"bad",None)
