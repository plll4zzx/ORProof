"""Historical time and origin checks on synthetic records only."""
from contextlib import redirect_stdout
from copy import deepcopy
from datetime import datetime, timedelta, timezone
from io import StringIO
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity, load
from core.measurements import assess, timestamp
from frontends.capacity import main, study

ROOT = Path(__file__).resolve().parents[1]/"examples/production"
NOW = "2026-12-20T07:00:00+08:00"


class Measurements(TestCase):
    def setUp(self):
        self.task = load(ROOT/"task.json")
        self.doc = load(ROOT/"capacities.json")
        self.rows = self.doc["records"]

    def study(self, now=NOW, scenario="normal"):
        return study(self.task, self.doc, "base", now, scenario)

    def test_zero_and_forecast_remain_distinct(self):
        original = self.study()
        self.assertEqual((original["status"], original["scope"], original["release"]),
                         ("analyzed", "conditional", "withheld"))
        self.assertEqual(original["measurements"]["values"], [3, 3, 0, 0])
        self.assertEqual(original["measurements"]["forecasts"], ["N2"])
        self.assertEqual(original["analysis"]["allocation"]["score"], (6, 0))
        self.assertEqual(original["valid_until"], "2026-12-19T23:30:00+00:00")
        self.rows.reverse()
        reordered = self.study()
        self.assertEqual(reordered["analysis"], original["analysis"])
        self.assertNotEqual(reordered["id"], original["id"])
        self.rows[0]["revision"] = "2"
        self.assertNotEqual(self.study()["id"], reordered["id"])

    def test_unusable_records_prevent_any_optimization(self):
        self.rows[0]["issued_at"] = "2026-12-20T06:30:01+08:00"
        self.rows[1]["valid_until"] = NOW
        self.rows[2]["value"] = None
        self.rows.pop()
        with patch("frontends.capacity.analyze", side_effect=AssertionError):
            result = self.study()
            self.assertEqual((result["status"], result["analysis"], result["measurements"]["values"]),
                             ("blocked", None, None))
            self.assertEqual([r["reasons"] for r in result["measurements"]["checks"]],
                             [["unavailable_at_cutoff"], ["expired"], ["unknown"], ["missing"]])
            later = self.study(now="2026-12-20T08:00:00+08:00")
            self.assertIn("snapshot_expired", later["reasons"])

    def test_forecast_needs_named_assumption_and_does_not_establish_fulfillment(self):
        with patch("frontends.capacity.analyze", side_effect=AssertionError):
            for scenario in (None, "alternative"):
                r = self.study(scenario=scenario)
                self.assertEqual(r["measurements"]["checks"][1]["reasons"], ["forecast_not_authorized"])
        self.rows[1].update(kind="observed", scenario=None, source="synthetic-counter")
        observed = self.study(scenario=None)
        self.assertEqual(observed["scope"], "snapshot")
        self.assertEqual(observed["measurements"]["source_authenticity"], "unverified")
        self.assertEqual(observed["release"], "withheld")

    def test_integer_clock_oracle_across_offsets_and_endpoints(self):
        zero = datetime(2026, 1, 1, tzinfo=timezone.utc)
        def at(seconds, hours):
            return (zero+timedelta(seconds=seconds)).astimezone(timezone(timedelta(hours=hours))).isoformat()
        for issued, start, now, unknown in product((-1, 0, 1), (-1, 0, 1), (0, 9, 10, 11), (False, True)):
            row = dict(self.rows[0], issued_at=at(issued, 9), valid_from=at(start, -4),
                       valid_until=at(10, 0), value=None if unknown else 0)
            result = assess(dict(self.doc, records=[row]), subject=self.doc["subject"], field=self.doc["field"],
                            keys=["N1"], unit="piece", kind="Nat", cutoff=at(0, 8), now=at(now, -7))
            ok = max(issued, start) <= 0 and now < 10 and not unknown
            self.assertEqual(result["status"] == "ready", ok)
            self.assertEqual(result["values"], [0] if ok else None)

    def test_shape_units_time_and_lineage_errors(self):
        for delta, code in ((dict(key="foreign"), "E_KEY"), (dict(key="N2"), "E_DUPLICATE"),
                            (dict(unit="kg"), "E_UNIT"), (dict(revision=""), "E_LABEL"),
                            (dict(source=" "), "E_LABEL"), (dict(kind="estimated"), "E_SOURCE"),
                            (dict(kind="forecast"), "E_LABEL"), (dict(scenario="normal"), "E_SOURCE"),
                            (dict(valid_until="2026-12-20T06:10:00+08:00"), "E_TIME"),
                            (dict(value=False), "E_TYPE"), (dict(value=-1), "E_RANGE"),
                            (dict(value=4), "E_VERSION"), (dict(extra=True), "E_UNKNOWN")):
            doc = deepcopy(self.doc)
            doc["records"][0].update(delta)
            with self.subTest(delta=delta), self.assertRaisesRegex(Diagnostic, code):
                study(self.task, doc, "base", NOW, "normal")
        for s in ("2026-12-20", "2026-12-20T06:00:00", "2026-12-20T06:00:00-00:00",
                  "2026-12-20T06:00:00+03:61", "2026-13-20T06:00:00Z", "0001-01-01T00:00:00+08:00"):
            with self.assertRaisesRegex(Diagnostic, "E_TIME"):
                timestamp(s, "/time")
        with self.assertRaisesRegex(Diagnostic, "E_TIME"):
            self.study(now="2026-12-20T06:29:59+08:00")

    def test_scope_change_proposal_and_task_expiry(self):
        for case in ("loss1", "repair1"):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                study(self.task, self.doc, case, NOW, "normal")
        self.task["revision"] += "-new"
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            self.study()
        self.task["provenance"]["valid_until"] = "2026-12-20T06:45:00+08:00"
        self.doc["subject"] = identity("allocation-input", self.task)
        self.assertEqual(self.study()["reasons"], ["snapshot_expired"])
        self.assertEqual(self.study(now="2026-12-20T06:44:59+08:00")["valid_until"],
                         "2026-12-19T22:45:00+00:00")
        self.task["provenance"]["kind"] = "observed"
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            self.study()

    def test_independent_pin_and_blocked_history(self):
        with TemporaryDirectory() as tmp:
            saved = Path(tmp)/"study.json"
            def cli(*args):
                with redirect_stdout(StringIO()):
                    return main([str(ROOT/"task.json"), str(ROOT/"capacities.json"), "--case", "base",
                                 "--now", NOW, *map(str, args)])
            self.assertEqual(cli("--output", saved), 1)
            blocked = load(saved)
            self.assertEqual(blocked["status"], "blocked")
            old = ("--replay", saved, "--expect", blocked["receipt"])
            self.assertEqual(cli(*old), 1)
            self.assertEqual(cli(*old, "--scenario", "normal"), 2)
            self.assertEqual(cli("--output", saved, "--scenario", "normal"), 2)
            fresh = saved.with_name("new.json")
            self.assertEqual(cli("--output", fresh, "--scenario", "normal"), 0)
            report = load(fresh)
            args = ("--replay", fresh, "--expect", report["receipt"], "--scenario", "normal")
            self.assertEqual(cli(*args), 0)
            report["scope"] = "snapshot"
            fresh.write_text(json.dumps(report))
            self.assertEqual(cli(*args), 2)
