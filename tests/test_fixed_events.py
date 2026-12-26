"""Fixed snapshots with permanent commitments and independently pinned restart state."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from contextlib import closing
import sqlite3
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.decision import Replay
from core.fixed_events import FixedSnapshots, LOCKS, SCHEMA, next_snapshot
from core.math import Diagnostic, identity
from frontends.fixed_events import run

RAW = (Path(__file__).resolve().parents[1]/"examples/semantics/production.json").read_bytes()
ORIGIN = sha256(RAW).hexdigest()


def events():
    hold = dict(source="operations", id="hold", kind="freeze", at=1,
                data=dict(parent=ORIGIN, point=[5, 0], variables=["x"]))
    up = dict(source="rules", id="up", kind="rhs", at=3,
              data=dict(parent=next_snapshot(hold), scenario="d10", rule="demand", value=21))
    down = dict(source="rules", id="down", kind="rhs", at=4,
                data=dict(parent=next_snapshot(up), scenario="d10", rule="demand", value=12))
    price = dict(source="pricing", id="quote", kind="price", at=5,
                 data=dict(parent=next_snapshot(down), variable="x", value=4))
    return [hold, dict(hold, at=2), up, down, price]


def stream(rows):
    return dict(schema=SCHEMA, origin=ORIGIN, events=rows)


class EventProtocol(TestCase):
    @staticmethod
    def fake(raw, **opts):
        # Only protocol tests use this stand-in. Real receipts are tested below.
        return dict(id=sha256(raw).hexdigest(), result=dict(best=dict(point=[5,0], value=15)),
                    scope=dict(input=sha256(raw).hexdigest()))

    def test_stale_source_duplicate_or_unauthorized_change(self):
        first, repeat, up = events()[:3]
        def attempt(row):
            Replay(FixedSnapshots(RAW, self.fake), [first, row]).run()
        for row, code in ((dict(up, source="pricing"), "E_AUTHORITY"),
                          (dict(up, data=dict(up["data"], parent=ORIGIN)), "E_STALE"),
                          (dict(up, data=dict(up["data"], scenario=LOCKS, rule="v0_le")), "E_EVENT"),
                          (dict(up, data=dict(up["data"], value=True)), "E_CORRESPONDENCE"),
                          (dict(repeat, data=dict(repeat["data"], point=[4,1])), "E_DUPLICATE")):
            with self.subTest(code=code), self.assertRaisesRegex(Diagnostic, code):
                attempt(row)

    def test_freeze_requires_exact_decision_and_distinct_names(self):
        for fields in (dict(point=[0,3]), dict(point=[5,False]), dict(variables=["x","x"]),
                       dict(variables=["other"]), dict(variables=[])):
            first = events()[0]
            first["data"].update(fields)
            with self.assertRaises(Diagnostic):
                Replay(FixedSnapshots(RAW, self.fake), [first]).run()

    def test_prefix_does_not_read_future_and_rejects_changed_origin(self):
        rows = events()
        with patch("frontends.fixed_events.certify", new=self.fake):
            prefix = run(RAW, stream(rows), stop=2)
            self.assertEqual(run(RAW, stream(rows[:2]+[None]), stop=2), prefix)
            self.assertEqual(prefix["inputs"]["events"], rows[:2])
        with patch("frontends.fixed_events.certify", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
                run(RAW+b" ", stream(rows))
            with self.assertRaisesRegex(Diagnostic,"/stream"):
                run(RAW, stream(rows*7))

    def test_parent_chain_and_rollback_detection(self):
        with TemporaryDirectory() as work, patch("frontends.fixed_events.certify", new=self.fake):
            db = Path(work)/"state.db"
            rows = events()
            first = run(RAW, stream(rows), stop=1, state=db)
            with self.assertRaisesRegex(Diagnostic, "E_STALE"):
                run(RAW, stream(rows), state=db)
            saved = first["checkpoint"]
            changed = deepcopy(rows)
            changed[0]["id"] += "X"
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                run(RAW, stream(changed), state=db, expected=saved)
            end = run(RAW, stream(rows), state=db, expected=saved)
            with self.assertRaisesRegex(Diagnostic, "E_STALE"):
                run(RAW, stream(rows), state=db, expected=saved)
            with closing(sqlite3.connect(db)) as conn, conn:
                conn.execute("UPDATE events SET result='{}' WHERE seq=1")
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                run(RAW, stream(rows), state=db, expected=end["checkpoint"])

    def test_failed_proof_cannot_advance_the_checkpoint(self):
        def rejected(raw, **opts):
            if "compare_with" in opts:
                raise Diagnostic("E_KERNEL", "/receipt", "accepted", "unknown")
            return self.fake(raw, **opts)
        with TemporaryDirectory() as work:
            db = Path(work)/"state.db"
            with patch("frontends.fixed_events.certify", new=rejected):
                with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                    run(RAW, stream(events()), state=db)
            with closing(sqlite3.connect(db)) as conn, conn:
                self.assertEqual(conn.execute("SELECT COUNT(*) FROM events").fetchone(), (0,))
            with patch("frontends.fixed_events.certify", new=self.fake):
                self.assertEqual(run(RAW, stream(events()), state=db, stop=1)["consumed"], 1)

    def test_same_values_do_not_restore_previous_snapshot(self):
        rows = events()
        rows[3]["data"]["value"] = 10
        with patch("frontends.fixed_events.certify", new=self.fake):
            result = run(RAW, stream(rows[:4]))
            left, right = [result["results"][i]["state"] for i in (0, 3)]
            self.assertEqual(left["input"], right["input"])
            self.assertNotEqual(left["snapshot"], right["snapshot"])
            rows[4]["data"]["parent"] = left["snapshot"]
            with self.assertRaisesRegex(Diagnostic, "E_STALE"):
                run(RAW, stream(rows))


class EventEvidence(TestCase):
    def test_kernel_rebuild_and_manual_stop(self):
        rows = events()
        with TemporaryDirectory() as work:
            db = Path(work)/"state.db"
            first = run(RAW, stream(rows), stop=2, state=db)
            report = run(RAW, stream(rows), state=db, expected=first["checkpoint"])
        self.assertEqual(report, run(RAW, stream(rows)))
        self.assertEqual(report["initial"]["id"], report["manifest"]["initial"])
        self.assertEqual(report["release"], "withheld")
        history = report["results"]
        self.assertEqual([r["outcome"]["status"] for r in history],
                         ["rechecked", "duplicate", "manual", "rechecked", "rechecked"])
        self.assertEqual(history[0]["state"], history[1]["state"])
        self.assertEqual([history[i]["outcome"]["receipt"]["transition"]["prior_status"]["status"]
                          for i in (0,2,3,4)], ["still_optimal","infeasible","unavailable","still_optimal"])
        for row in history:
            self.assertEqual(row["state"]["commitments"], dict(x=5))
        self.assertIsNone(history[2]["state"]["decision"])
        damaged = history[2]["outcome"]["receipt"]
        self.assertIn("conflictNow", damaged["axioms"])
        self.assertEqual({v["scenario"] for v in damaged["conflict"]["members"]}, {"d10", LOCKS})
        self.assertFalse(damaged["transition"]["recheck"]["feasible"])
        self.assertEqual(history[3]["state"]["decision"], dict(point=[5,2], value=25))
        self.assertEqual(history[4]["state"]["decision"], dict(point=[5,2], value=30))
        self.assertIsNone(history[4]["outcome"]["receipt"]["transition"]["retained"])
        self.assertEqual(report["id"], identity(SCHEMA, {k:v for k,v in report.items() if k != "id"}))
