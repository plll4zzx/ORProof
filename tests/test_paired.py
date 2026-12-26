"""Keep failed comparisons in the denominator and reconstruct all attempts from pinned programs."""
from contextlib import closing, redirect_stdout
from io import StringIO
from itertools import product
import json
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity, load
from core.program import lower
from core.synthesis import paired
from frontends.paired import main
from frontends.program_text import parse
from tests.test_synthesis import EX, TASK, BAD, EQUAL, EMPTY

DATA = [load(EX/"analysis/bad_order.json"), *load(EX/"synthesis/holdout.json")]
PANEL = [TASK.contract.problem.bind(x).id for x in DATA]
ARMS = [(name, identity("fixture", name), lower(TASK.contract.problem,
         parse((EX/"program"/(name+".orp")).read_text())[0])) for name in ("greedy", "move_first")]
LIMITS = dict(paths=100, fuel=100000, limit=100000)


def study(arms=ARMS, **changes):
    policy = dict(population="held_out", size=len(DATA), limits=dict(LIMITS, **changes), seen=[EQUAL.id, EMPTY.id])
    return paired.Comparison("test", TASK, arms, policy)


class ComparisonTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.file = Path(tmp.name)/"ledger.db"

    def assign(self, **limits):
        plan = study(**limits)
        session = paired.PairedRound(self.file, "test", plan.assign(PANEL, expected=plan.pin))
        return session, session.start()["pin"]

    def test_registration_before_assignment_and_overlap(self):
        plan = study()
        for panel in (PANEL[:-1], PANEL[1:]+[EQUAL.id], PANEL[1:]+[PANEL[1]], PANEL[1:]+["bad"]):
            with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
                plan.assign(panel, expected=plan.pin)
        for change in (study(paths=1), study(ARMS[::-1])):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                change.assign(PANEL, expected=plan.pin)
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            study(paths=True)
        with self.assertRaisesRegex(Diagnostic, "E_DUPLICATE"):
            study(ARMS*2)
        session, pin = self.assign()
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            session.evaluate(lambda: self.fail("read before pin"), expected=plan.pin)
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            session.evaluate(lambda: DATA[::-1], expected=pin)
        self.assertEqual(session.audit(expected=pin)["unrecorded"], 8)
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            session.evaluate(lambda: self.fail("reopened"), expected=pin)

    def test_first_counterexample_does_not_hide_other_slots(self):
        session, pin = self.assign()
        result = session.evaluate(lambda: DATA, expected=pin)["evaluation"]
        self.assertEqual(result["status"], "incomplete")
        self.assertEqual(result["summary"]["greedy"]["statuses"], {"checked": 3, "counterexample": 1})
        other = result["summary"]["move_first"]
        self.assertEqual((other["total"], other["checked"], other["paired"], other["unpaired"]), (4, 4, 3, 1))
        self.assertEqual(result["rows"][0]["greedy"]["paths"], 4)
        self.assertEqual(session.replay(expected=pin)["evaluation"], result)
        with closing(sqlite3.connect(self.file)) as db, db:
            db.execute("DELETE FROM paired_attempts WHERE slot=0")
        for method in (session.audit, session.replay):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                method(expected=pin)

    def test_compare_all_machine_assignments_without_interpreter(self):
        policy = load(EX/"synthesis/paired-policy.json")
        plan = paired.Comparison("demo", TASK, ARMS, policy)
        panel = plan.assign(load(EX/"synthesis/paired-panel.json"), expected=plan.pin)
        self.assertEqual(panel.overlap, 5)
        public_only = paired.Comparison("demo", TASK, ARMS, dict(policy, population="held_out"))
        with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
            public_only.assign(list(panel.panel), expected=public_only.pin)
        data = load(EX/"synthesis/paired-inputs.json")
        out = panel._evaluate(*panel.freeze(), panel.inputs(data))
        for sample, row in zip(data, out["rows"]):
            jobs = sample["p"]
            bound = max(max(jobs), (sum(jobs)+1)//2)
            first = next((i for i, t in enumerate(jobs) if 3*t > 2*bound), 0)
            reordered = [jobs[first], *jobs[:first], *jobs[first+1:]]
            for label, order in (("greedy", jobs), ("move_first", reordered)):
                scores = []
                for machines in product(range(2), repeat=len(order)):
                    loads = [0, 0]
                    for machine, duration in zip(machines, order):
                        if loads[machine] > loads[1-machine]:
                            break
                        loads[machine] += duration
                    else:
                        scores.append(max(loads))
                cell = row[label]
                self.assertEqual(len(scores), cell["paths"])
                if 3*max(scores) > 4*bound:
                    self.assertEqual(cell["status"], "counterexample")
                else:
                    self.assertEqual(cell["objective"], {"rat": [max(scores), 1]})
        summary = out["summary"]["move_first"]
        self.assertEqual((summary["degraded"], summary["worst_index"]), (1, 4))
        self.assertEqual(summary["worst_observed_loss"], {"rat": [1, 1]})

    def test_tampered_outcome_and_digest(self):
        session, pin = self.assign()
        result = session.evaluate(lambda: DATA, expected=pin)["evaluation"]
        result["summary"]["greedy"]["total"] -= 1
        with closing(sqlite3.connect(self.file)) as db, db:
            db.execute("UPDATE rounds SET outcome=?", (json.dumps(result),))
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            session.replay(expected=pin)

    def test_middle_interruption_persists_prefix_but_no_score(self):
        session, pin = self.assign()
        original = paired.trial
        def interrupt(program, task, x, limits):
            if x.id != BAD.id:
                raise KeyboardInterrupt()
            return original(program, task, x, limits)
        with patch.object(paired, "trial", interrupt), self.assertRaises(KeyboardInterrupt):
            session.evaluate(lambda: DATA, expected=pin)
        audit = session.audit(expected=pin)
        self.assertEqual((audit["stage"], audit["recorded"], audit["unrecorded"]), ("evaluating", 2, 6))
        self.assertFalse(audit["replayed"])
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            session.replay(expected=pin)
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            session.evaluate(lambda: self.fail("reopened"), expected=pin)

    def test_fuel_enumeration_and_path_limits(self):
        for key, reason in (("paths", "path_limit"), ("limit", "enumeration_limit"), ("fuel", "E_FUEL")):
            plan = study(**{key: 1})
            panel = plan.assign(PANEL, expected=plan.pin)
            out = panel._evaluate(*panel.freeze(), panel.inputs(DATA))
            other = out["summary"]["move_first"]
            self.assertEqual((other["paired"], other["unpaired"], other["worst_observed_loss"]), (0, 4, None))
            for row in out["rows"]:
                cell = row["move_first"]
                self.assertTrue(cell["status"] == reason or reason in cell["reasons"])

    def test_signed_loss_both_directions_and_missing(self):
        def point(value):
            return dict(status="checked" if value is not None else "unknown", objective=value)
        rows = [dict(a=point(a), b=point(b)) for a,b in [(None, 100), (-2, 1), (3, -1), (0, 0)]]
        for direction, loss, slot in (("maximize", 4, 2), ("minimize", 3, 1)):
            row = paired.summarize(rows, ["a", "b"], direction)["b"]
            self.assertEqual((row["degraded"], row["worst_index"], row["worst_observed_loss"]),
                             (1, slot, {"rat": [loss, 1]}))

    def test_cli_maximization_without_input_on_replay(self):
        def write(name, data):
            path = self.file.parent/name
            path.write_text(json.dumps(data))
            return str(path)
        from core.problem import declare
        problem = EX/"knapsack.json"
        items = [load(EX/"items.json"), dict(n=1, capacity=4, w=[4], v=[7])]
        panel = write("panel", [declare(load(problem)).bind(x).id for x in items])
        policy = write("policy", dict(population="public", size=2, seen=[], limits=LIMITS))
        options = ["--round", "pack", "--problem", str(problem), "--policy", policy,
                   "--contract", str(EX/"contracts/family_optimal.json"),
                   "--analysis", str(EX/"program/pack_analysis.json"),
                   "--arm", "tree", str(EX/"program/knapsack.orp"),
                   "--arm", "table", str(EX/"program/knapsack_dp.orp")]
        def cli(action, *args, code=0):
            sink = StringIO()
            with redirect_stdout(sink):
                self.assertEqual(main([action, *options, *args]), code, sink.getvalue())
            return json.loads(sink.getvalue())
        freeze = cli("freeze")
        self.assertFalse(self.file.exists())
        options.extend(["--db", str(self.file), "--panel", panel])
        assigned = cli("assign", "--expect", freeze["registration"])
        options.extend(["--expect", assigned["pin"]])
        result = cli("evaluate", "--inputs", write("input", items))
        self.assertEqual(result["summary"]["table"]["paired"], 2)
        self.assertEqual(cli("audit")["audit"]["recorded"], 4)
        self.assertEqual(cli("replay", "--result", "wrong", code=1)["code"], "E_EVIDENCE")
        self.assertTrue(cli("replay", "--result", result["result"])["replayed"])
