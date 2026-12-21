"""Direct dated rates must be pinned and give exact target quantities."""
from contextlib import redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
from itertools import product
import json
from tempfile import TemporaryDirectory
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity, load
from core.measurements import assess
from frontends.capacity import CONVERTED, main, study
from tests.test_measurements import ROOT, NOW


class RateScope(TestCase):
    def setUp(self):
        self.task = load(ROOT/"task.json")
        self.doc = load(ROOT/"capacity-times.json")
        self.rates = load(ROOT/"capacity-rates.json")
        self.row = self.doc["records"][0]
        self.rule = self.rates["rules"][0]

    def study(self):
        return study(self.task, self.doc, "base", NOW, "normal", rates=self.rates)

    def test_rate_window_controls_the_entire_decision(self):
        result = self.study()
        self.assertEqual((result["schema"], result["status"], result["release"]),
                         (CONVERTED, "analyzed", "withheld"))
        self.assertEqual(result["valid_until"], "2026-12-19T23:10:00+00:00")
        check = result["measurements"]
        self.assertEqual(check["values"], [3,3,0,0])
        self.assertEqual(check["scope"], "conditional")
        self.assertEqual(check["forecasts"], ["N2"])
        self.assertEqual(check["checks"][1]["conversion"]["factor"], {"rat":[1,30]})
        self.assertNotIn("conversion", check["checks"][2])
        direct = study(self.task, load(ROOT/"capacities.json"), "base", NOW, "normal")
        self.assertEqual(result["analysis"], direct["analysis"])
        self.assertNotEqual(result["id"], direct["id"])
        self.rule["revision"] = "next"
        self.assertNotEqual(result["id"], self.study()["id"])

    def test_late_and_expired_rates_never_enter_solver(self):
        self.rule["issued_at"] = "2026-12-20T06:30:01+08:00"
        self.rule["valid_from"] = "2026-12-20T06:30:02+08:00"
        self.rates["rules"][1]["valid_until"] = "2026-12-19T23:00:00Z"
        with patch("frontends.capacity.analyze", side_effect=AssertionError):
            r = self.study()
            self.assertEqual((r["status"],r["analysis"],r["measurements"]["values"]), ("blocked",None,None))
            self.assertEqual([x["reasons"] for x in r["measurements"]["checks"]],
                             [["rate_unavailable_at_cutoff","rate_not_yet_valid"],["rate_expired"],[],[]])
            self.row["value"] = None
            self.rule["record"] = identity("measurement", self.row)
            self.assertIn("unknown", self.study()["measurements"]["checks"][0]["reasons"])

    def test_no_implicit_conversion_rounding_or_shared_rules(self):
        with patch("frontends.capacity.analyze", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "E_UNIT"):
                study(self.task, self.doc, "base", NOW, "normal")
            for changes in (dict(source=""),dict(revision=""),dict(record="0"*64),dict(from_unit="kg"),
                            dict(key="X1"),dict(key="foreign"),dict(factor=True),dict(factor=0),
                            dict(factor=-1),dict(factor=1),dict(factor=4),dict(factor={"rat":[1,0]}),
                            dict(valid_until=self.rule["issued_at"])):
                rates = deepcopy(self.rates)
                rates["rules"][0].update(changes)
                with self.subTest(changes=changes), self.assertRaises(Diagnostic):
                    study(self.task, self.doc, "base", NOW, "normal", rates=rates)
            for rates in (dict(self.rates, field="other"), dict(self.rates,subject="other"),
                          dict(self.rates, unit="box"), dict(self.rates, rules=self.rates["rules"]*2),
                          dict(self.rates, rules=self.rates["rules"][:1])):
                with self.assertRaises(Diagnostic):
                    study(self.task, self.doc, "base", NOW, "normal", rates=rates)
            self.row["revision"] = "new"
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                self.study()

    def test_cross_products_agree_with_signed_and_integral_conversion(self):
        rates = dict(self.rates, rules=[self.rule])
        doc = dict(self.doc, records=[self.row])
        options = dict(subject=doc["subject"], field=doc["field"], keys=["N1"], unit="piece",
                       cutoff="2026-12-20T06:30:00+08:00", now=NOW, rates=rates)
        for a,b,c,d in product((-2,0,1,3), (1,2,3), (1,2,3), (1,2,5)):
            self.row["value"] = {"rat":[a,b]}
            self.rule.update(record=identity("measurement", self.row), factor={"rat":[c,d]})
            num, den = assess(doc, kind="Rat", **options)["values"][0]["rat"]
            self.assertEqual(num*b*d, den*a*c)
            self.assertGreater(den, 0)
            for kind in ("Int", "Nat"):
                if (a*c) % (b*d) or (kind == "Nat" and a < 0):
                    with self.assertRaises(Diagnostic):
                        assess(doc, kind=kind, **options)
                else:
                    self.assertEqual(assess(doc, kind=kind, **options)["values"], [a*c//(b*d)])

    def test_rate_pin_and_replay_bind_original_bytes(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/"report.json"
            file = Path(tmp)/"rates.json"
            file.write_bytes((ROOT/"capacity-rates.json").read_bytes())
            pin = sha256(file.read_bytes()).hexdigest()
            def run(*args, code=2):
                log = StringIO()
                with redirect_stdout(log):
                    status = main(list(map(str,[ROOT/"task.json",ROOT/"capacity-times.json","--case","base",
                                                "--now",NOW,"--scenario","normal",*args])))
                self.assertEqual(status, code, log.getvalue())
                return json.loads(log.getvalue())

            with patch("frontends.capacity.analyze", side_effect=AssertionError):
                run("--output", out, "--rates", file)
                run("--output", out, "--expect-rates", pin)
                run("--output", out, "--rates", file, "--expect-rates", "0"*64)
                self.assertFalse(out.exists())
            opts = ["--rates", file, "--expect-rates", pin]
            saved = run(*opts, "--output", out, code=0)
            replay = ["--replay", out, "--expect", saved["receipt"]]
            self.assertEqual(run(*opts,*replay,code=0), saved)
            file.write_bytes(file.read_bytes()+b" ")
            with patch("frontends.capacity.analyze", side_effect=AssertionError):
                run(*opts,*replay)
            opts[-1] = sha256(file.read_bytes()).hexdigest()
            self.assertEqual(run(*opts,*replay)["diagnostic"]["code"], "E_EVIDENCE")
            self.rule["private-marker"] = 1
            file.write_text(json.dumps(self.rates))
            opts[-1] = sha256(file.read_bytes()).hexdigest()
            rejected = run(*opts,*replay)
            self.assertNotIn("private-marker", str(rejected))
            self.assertEqual(rejected["diagnostic"]["path"], "/rates/rules/0")
