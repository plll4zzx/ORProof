"""The exposure chain covers assigned inputs even after a failed or interrupted evaluation."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity
from core.problem import declare
from core.synthesis.contacts import GENESIS, ScreenedComparison, ScreenedRound, signature
from core.synthesis.queue import FRESH
from frontends import contact_panel, paired
from tests.test_paired import TASK, ARMS, DATA, LIMITS


def contacts(data):
    return [signature(TASK.contract.problem.bind(x)) for x in data]


def session(path, name, data, history=GENESIS, *, population="held_out", arms=ARMS,
            head=None, supplied=None, seen=(), training=FRESH):
    policy = dict(population=population, size=len(data), limits=LIMITS, seen=list(seen))
    plan = ScreenedComparison(name, TASK, arms, policy, 50, history, training=training)
    panel = plan.assign(contacts(data) if supplied is None else supplied, expected=plan.pin)
    return ScreenedRound(path, name, panel, head=head)


class Exposure(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.file = Path(temp.name)/"contacts.db"

    def test_public_cli_and_no_second_assignment(self):
        def command(entry, *args, code=0):
            log = StringIO()
            with redirect_stdout(log):
                self.assertEqual(entry(list(map(str,args))), code)
            return json.loads(log.getvalue())

        root = Path(__file__).resolve().parents[1]/"examples"
        panel = self.file.parent/"panel.json"
        inputs = root/"synthesis/paired-inputs.json"
        model = root/"two_machines.json"
        opts = ["--round", "public", "--problem", model, "--contract", root/"analysis/b01.json",
                "--analysis", root/"analysis/offline.json", "--policy", root/"synthesis/paired-policy.json",
                "--arm", "greedy", root/"program/greedy.orp", "--arm", "move", root/"program/move_first.orp",
                "--history", "initial", "--calls", 50]
        first = command(paired.main, "freeze", *opts)
        prep = ["--problem", model, "--inputs", inputs, "--output", panel]
        self.assertEqual(command(contact_panel.main, *prep)["size"], 5)
        command(contact_panel.main, *prep, code=1)
        opts.extend(["--panel", panel, "--db", self.file])
        assigned = command(paired.main, "assign", *opts, "--expect", first["registration"])
        command(paired.main, "assign", *opts, "--expect", first["registration"], code=1)
        opts.extend(["--expect", assigned["pin"]])
        self.assertEqual(command(paired.main, "evaluate", *opts, "--inputs", inputs,
                                 "--head", GENESIS, code=1)["code"], "E_EVIDENCE")
        opts.extend(["--head", assigned["head"]])
        result = command(paired.main, "evaluate", *opts, "--inputs", inputs, code=1)
        self.assertEqual(result["status"], "incomplete")
        replayed = command(paired.main, "replay", *opts, "--result", result["result"], code=1)
        self.assertEqual(replayed, dict(result, replayed=True))

    def test_prior_declared_training_ids_and_history_capacity(self):
        seen = [contacts(DATA[1:2])[0]["instance"]]
        with self.assertRaisesRegex(Diagnostic, "/training"):
            session(self.file, "one", DATA[:1], seen=seen).start()
        first = session(self.file, "one", DATA[:1], seen=seen, training=DATA[1:2]).start()
        with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
            session(self.file, "two", DATA[1:2], first["history"]).start()
        with patch("core.synthesis.contacts.MAX_SAMPLES", 2):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                session(self.file, "two", DATA[2:3], first["history"]).start()
        with closing(sqlite3.connect(self.file)) as db, db:
            self.assertEqual(db.execute("SELECT name FROM rounds").fetchall(), [("one",)])

    def test_training_permutations_block_first_and_future_panels(self):
        raw = DATA[0]
        other = dict(raw, p=raw["p"][::-1])
        params = dict(seen=[contacts([raw])[0]["instance"]], training=[raw])
        with self.assertRaisesRegex(Diagnostic, "/history"):
            session(self.file, "one", [other], **params).start()
        first = session(self.file, "one", DATA[1:2], **params).start()
        with self.assertRaisesRegex(Diagnostic, "/history"):
            session(self.file, "two", [other], first["history"]).start()
        with closing(sqlite3.connect(self.file)) as db, db:
            self.assertEqual(db.execute("SELECT seq,name FROM exposures").fetchall(), [(1,"one")])
            saved = json.loads(db.execute("SELECT decision FROM rounds").fetchone()[0])
            self.assertEqual(saved["plan"]["training"], contacts([raw]))
        self.assertEqual(session(self.file, "one", DATA[1:2], head=first["history"], **params)
                         .audit(expected=first["pin"])["stage"], "frozen")

    def test_public_id_only_history_requires_backfill_and_protects_reserved_inputs(self):
        seen = [contacts(DATA[:1])[0]["instance"]]
        first = session(self.file, "public", DATA[1:2], population="public", seen=seen).start()
        with self.assertRaisesRegex(Diagnostic, "/training"):
            session(self.file, "next", DATA[2:3], first["history"]).start()
        second = session(self.file, "next", DATA[2:3], first["history"], seen=seen,
                         training=DATA[:1]).start()
        raw = DATA[2]
        for item in (raw, dict(raw, p=raw["p"][::-1])):
            with self.assertRaisesRegex(Diagnostic, "/training"):
                session(self.file, "leak", DATA[3:4], second["history"], population="public",
                        training=[item], seen=[contacts([item])[0]["instance"]]).start()
        session(self.file, "last", DATA[3:4], second["history"], seen=seen).start()

    def test_training_must_bind_all_declared_ids_in_order(self):
        rows = contacts(DATA[:2])
        seen = [r["instance"] for r in rows]
        for samples in (None, [], DATA[:1], DATA[:3], DATA[:2][::-1], DATA[:1]*2, rows):
            with self.subTest(samples=samples), self.assertRaises(Diagnostic):
                session(self.file, "one", DATA[2:3], seen=seen, training=samples)
        self.assertFalse(self.file.exists())

    def test_training_registration_is_pinned_in_both_cli_modes(self):
        root = Path(__file__).resolve().parents[1]/"examples"
        policy = self.file.with_suffix(".json")
        known = self.file.with_name("known.json")
        seen = [contacts(DATA[:1])[0]["instance"]]
        policy.write_text(json.dumps(dict(population="public", size=1, limits=LIMITS, seen=seen)))
        known.write_text(json.dumps(DATA[:1]))
        base = ["freeze","--round","new","--problem",root/"two_machines.json",
                "--contract",root/"analysis/b01.json","--analysis",root/"analysis/offline.json",
                "--policy",policy,"--calls",50,"--arm","first",root/"program/greedy.orp",
                "--arm","second",root/"program/move_first.orp"]

        def freeze(*args, code=0):
            log = StringIO()
            with redirect_stdout(log):
                self.assertEqual(paired.main(list(map(str,[*base,*args]))), code)
            return json.loads(log.getvalue())

        self.assertEqual(freeze("--training",known,code=1)["code"], "E_SCOPE")
        base.extend(["--history","initial"])
        for extra in ([], ["--slot-ms",1000]):
            report = freeze(*extra, "--training", known)
            self.assertNotEqual(report["registration"], freeze(*extra)["registration"])
            self.assertEqual(report["plan"]["training"], contacts(DATA[:1]))
            self.assertEqual(report["independent_access"], "unverified")
        known.write_text(json.dumps(DATA[1:2]))
        self.assertEqual(freeze("--training", known,code=1)["code"], "E_SPLIT")

    def test_public_and_permuted_contacts_block_renamed_trials(self):
        first = session(self.file, "public", DATA[:1], population="public").start()
        raw = DATA[0]
        permuted = dict(raw, p=raw["p"][::-1])
        a,b = contacts([raw, permuted])
        self.assertNotEqual(a["instance"], b["instance"])
        self.assertEqual(a["profile"], b["profile"])
        for data in ([raw], [permuted], [DATA[1],dict(DATA[1],p=DATA[1]["p"][::-1])]):
            with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
                session(self.file, "other", data, first["history"], arms=ARMS[::-1]).start()
        second = session(self.file, "other", DATA[1:2], first["history"]).start()
        self.assertNotEqual(second["history"], first["history"])

    def test_failure_preserves_all_reservations_and_prevents_readmission(self):
        first = session(self.file, "one", DATA).start()
        current = session(self.file, "one", DATA, head=first["history"])
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            current.evaluate(lambda: DATA[:-1], expected=first["pin"])
        audit = current.audit(expected=first["pin"])
        self.assertEqual((audit["stage"], audit["spent"], audit["unrecorded"]), ("failed", True, len(DATA)*2))
        with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
            session(self.file, "again", DATA[-1:], first["history"]).start()
        with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
            session(self.file, "public", DATA[-1:], first["history"], population="public").start()
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            current.evaluate(lambda: self.fail("reopened"), expected=first["pin"])

    def test_claimed_signatures_checked_before_attempt(self):
        bad = contacts(DATA[:1])
        bad[0]["profile"] = identity("unrelated", 0)
        first = session(self.file, "one", DATA[:1], supplied=bad).start()
        current = session(self.file, "one", DATA[:1], supplied=bad, head=first["history"])
        with patch("core.synthesis.metered.attempt", side_effect=AssertionError) as run:
            with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
                current.evaluate(lambda: DATA[:1], expected=first["pin"])
            run.assert_not_called()
        self.assertEqual(current.audit(expected=first["pin"])["failed_phase"], "opening")

    def test_old_round_requires_current_chain_even_after_closure(self):
        first = session(self.file, "one", DATA[:1]).start()
        initial = session(self.file, "one", DATA[:1], head=first["history"])
        result = initial.evaluate(lambda: DATA[:1], expected=first["pin"])
        second = session(self.file, "two", DATA[1:2], first["history"]).start()
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            initial.replay(expected=first["pin"])
        now = session(self.file, "one", DATA[:1], head=second["history"])
        self.assertEqual(now.replay(expected=first["pin"])["evaluation"], result["evaluation"])
        with closing(sqlite3.connect(self.file)) as db, db:
            db.execute("DELETE FROM exposures WHERE name='two'")
            db.execute("DELETE FROM rounds WHERE name='two'")
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            now.audit(expected=first["pin"])

    def test_competing_registration_and_damaged_history(self):
        def reserve(i):
            try:
                return session(self.file, str(i), DATA[i:i+1]).start()
            except Diagnostic as exc:
                self.assertEqual(exc.code, "E_EVIDENCE")
        with ThreadPoolExecutor(2) as pool:
            results = list(pool.map(reserve, [0,1]))
        self.assertEqual(sum(bool(x) for x in results), 1)
        first = next(x for x in results if x)
        i = results.index(first)
        now = session(self.file, str(i), DATA[i:i+1], head=first["history"])
        with closing(sqlite3.connect(self.file)) as db, db:
            db.execute("UPDATE exposures SET head=?", (GENESIS,))
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            now.evaluate(lambda: self.fail("opened"), expected=first["pin"])

    def test_renaming_and_type_changes(self):
        def project(name, kind, v):
            p = declare(dict(schema="orproof.problem.v1", params={name:["Vec",2,kind]}, decisions={}, assumptions=[],
                             constraints=[], direction="minimize", objective=0))
            return signature(p.bind({name:v}))
        x = project("u","Nat",[1,2])
        y = project("v","Nat",[2,1])
        self.assertNotEqual(x["instance"], y["instance"])
        self.assertEqual(x["profile"], y["profile"])
        for changed in (project("v","Int",[1,2]), project("u","Nat",[1,1])):
            self.assertNotEqual(x["profile"], changed["profile"])
