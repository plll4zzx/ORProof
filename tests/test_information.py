"""One action per visible history, with independent rejection by the Lean kernel."""
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.information import analyze, revelation
from core.math import Diagnostic
from formal.semantics import certify
from frontends.semantics import main

D = Path(__file__).resolve().parents[1]/"examples"
MODEL = D/"tasks/periods-ab-model.json"
SIGNALS = D/"semantics/signals.json"
ACTIONS = D/"semantics/actions.json"
AB, INFO, POLICY = (p.read_bytes() for p in (MODEL, SIGNALS, ACTIONS))


def encode(value):
    return json.dumps(value, separators=(",", ":")).encode()


def contract(**changes):
    return encode(dict(json.loads(INFO), **changes))


class InformationTests(TestCase):
    def _failure(self, args, marker, status, code):
        with redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()) as err:
            self.assertEqual(main(args), status)
        self.assertNotIn(marker, out.getvalue()+err.getvalue())
        self.assertEqual(err.getvalue(), "")
        report = json.loads(out.getvalue())
        if status == 1:
            self.assertEqual(report["diagnostic"]["code"], code)
            self.assertTrue(report["diagnostic"]["redacted"])
        else:
            self.assertEqual(report, dict(status="open", error=code))
        return report

    def test_cli_masks_private_signals_and_keys(self):
        marker = "PrivateSignal_7459"
        with TemporaryDirectory() as work:
            source = Path(work)/(marker+".json")
            args = [str(MODEL), "--information", str(source), "--policy", str(ACTIONS)]
            with patch("formal.semantics.kernel.build") as backend:
                for doc, code in [(contract(decision_stage=1).replace(b"normal", marker.encode()), "E_FUTURE"),
                                  (contract(decision_stage=marker), "E_CORRESPONDENCE"),
                                  (contract(**{marker:1}), "E_UNKNOWN"),
                                  (encode({marker:1}), "E_MISSING")]:
                    source.write_bytes(doc)
                    result = self._failure(args, marker, 1, code)
                    if code == "E_FUTURE":
                        self.assertEqual(result["diagnostic"]["path"], "/policy/1/point")
                backend.assert_not_called()

    def test_cli_masks_runtime_paths_and_arguments(self):
        marker = "PrivatePath_3389"
        self._failure(["--allocation", marker], marker, 1, "E_ARGUMENT")
        with TemporaryDirectory() as work:
            self._failure([str(Path(work)/marker)], marker, 2, "FileNotFoundError")
        with patch("frontends.semantics.certify", side_effect=RuntimeError(marker)):
            self._failure([str(MODEL)], marker, 2, "RuntimeError")
        with patch("frontends.semantics.certify",
                   side_effect=Diagnostic("E_KERNEL", "/declaration", "accepted", marker)):
            self._failure([str(MODEL)], marker, 1, "E_KERNEL")

    def test_rule_inventory_survives_joint_omission(self):
        task = json.loads(AB)
        # Remove a redundant lock in both the source and the candidate translation.
        removed = task["scenarios"][0]["rows"].pop()
        self.assertTrue(removed["rule"].startswith("lock"))
        raw = encode(task)
        with self.assertRaisesRegex(Diagnostic, "source_sha256"):
            certify(raw, candidate=raw, information=INFO)
        with self.assertRaisesRegex(Diagnostic, "/rules"):
            certify(raw, candidate=raw, information=contract(source_sha256=sha256(raw).hexdigest()))

    def test_exact_scenarios_and_quantifier(self):
        cases = json.loads(INFO)["scenarios"]
        for rows in (cases[:1], cases[::-1], [cases[0]]*2,
                     [dict(cases[0], history=[]), cases[1]]):
            with self.subTest(rows=rows), self.assertRaises(Diagnostic):
                analyze(AB, contract(scenarios=rows))
        with self.assertRaisesRegex(Diagnostic, "quantifier"):
            analyze(encode(dict(json.loads(AB), quantifier="forall_exists")), INFO)

    def test_closed_schema_and_limits(self):
        cases = json.loads(INFO)["scenarios"]
        for doc in (contract(decision_stage=True), contract(decision_stage=-1),
                    contract(decision_stage=3), contract(extra=0), INFO+b" "*65536,
                    contract(scenarios=[dict(c, history=["x"]*17) for c in cases]),
                    INFO.replace(b'"decision_stage":', b'"decision_stage":2,"decision_stage":')):
            with self.subTest(length=len(doc)), self.assertRaises(Diagnostic):
                analyze(AB, doc)
        with self.assertRaisesRegex(Diagnostic, "/policy"):
            certify(AB, policy=POLICY)

    def test_reject_future_and_invalid_points(self):
        for k in [0, 1]:
            with self.subTest(stage=k), self.assertRaises(Diagnostic) as err:
                certify(AB, information=contract(decision_stage=k), policy=POLICY)
            self.assertEqual(err.exception.code, "E_FUTURE")
            self.assertEqual(err.exception.actual["visible"], ["normal"][:k])
        a, b = json.loads(POLICY)
        for actions in ([a], [b,a], [a,a], [a,b,b], [dict(a, other=1), b],
                        *([dict(a, point=p), b] for p in [[2,False,1], [2,0], [2,2,2], [2,-1,2]])):
            with self.subTest(actions=actions), self.assertRaises(Diagnostic):
                analyze(AB, INFO, encode(actions))

    def test_last_signal_and_exact_replay(self):
        args = [str(MODEL), "--information", str(SIGNALS), "--policy", str(ACTIONS)]
        with redirect_stdout(StringIO()) as stream:
            self.assertEqual(main(args), 0)
        report = json.loads(stream.getvalue())
        self.assertEqual(report["status"], "instance_infeasible")
        self.assertIsNone(report["result"]["best"])
        result = report["information"]
        self.assertEqual((result["earliest"], result["feasible"], result["blocked_prefix"]),
                         (2, True, ["normal"]))
        self.assertEqual(result["actions"], json.loads(POLICY))
        self.assertEqual(result["release"], "withheld")
        for name in ["stageNow", "submittedNow", "zeroNow", "thresholdNow", "excludedNow", "decisionNow"]:
            self.assertIn(name, report["axioms"])
        with TemporaryDirectory() as work:
            saved = Path(work)/"receipt.json"
            saved.write_bytes(encode(report))
            with redirect_stdout(StringIO()):
                self.assertEqual(main(args+["--replay",str(saved)]), 0)
        changed = INFO.replace(b"normal", b"closed")
        with self.assertRaisesRegex(Diagnostic, "/replay"):
            certify(AB, information=changed, policy=POLICY, replay=report)

    def test_never_distinguished(self):
        cases = json.loads(INFO)["scenarios"]
        doc = contract(scenarios=[dict(r, history=["x","x"]) for r in cases])
        report = certify(AB, information=doc)
        r = report["information"]
        self.assertEqual((r["earliest"], r["witness"], r["feasible"]), (None, None, False))
        self.assertEqual(r["blocked_prefix"], ["x","x"])
        self.assertIn("excludedNow", report["axioms"])

    def test_stage_zero_with_common_decision(self):
        raw = (D/"tasks/periods-bc-model.json").read_bytes()
        info = json.loads(revelation(raw))
        for c in info["scenarios"]:
            c["history"] = []
        result = certify(raw, information=encode(info))["information"]
        self.assertEqual((result["earliest"], result["feasible"], result["blocked_prefix"]), (0,True,None))
        self.assertEqual([a["point"] for a in result["witness"]], [[2,0,0]]*2)

    def test_lean_rejects_missing_inventory(self):
        cases = json.loads(INFO)["scenarios"]
        cases[0]["rules"].pop()
        doc = contract(scenarios=cases)
        with patch("formal.semantics.analyze", return_value=analyze(AB, INFO)):
            with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                certify(AB, information=doc)

    def test_lean_rejects_future_and_false_cutoff(self):
        doc = contract(decision_stage=1)
        valid = analyze(AB, doc)
        for policy, forged in [(POLICY,dict(valid, actions=json.loads(POLICY))),
                               (None,dict(valid, earliest=1, feasible=True, blocked_prefix=[])),
                               (None,dict(valid, blocked_prefix=["nonexistent"]))]:
            with self.subTest(forged=forged), patch("formal.semantics.analyze", return_value=forged):
                with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                    certify(AB, information=doc, policy=policy)
