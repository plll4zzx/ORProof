"""Development controls only. No externally selected instance belongs here."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from formal import kernel
from tests.p7 import m4_challenge as study

agent = study.agent


class Protocol(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"session"
        # Synthetic protocol control. Coarse host clocks can return the same
        # timestamp twice. Real submissions must still be strictly ordered.
        with patch.object(study,"now",return_value="2020-01-01T00:00:00+00:00"):
            self.pin = study.freeze(self.path, [])
        self.record = load(self.path/"freeze.json")
        self.raw = study.draw("regression", 3)
        t = "2020-01-01T00:00:01+00:00"
        self.selection = dict(actor="reviewer", selected=t, freeze=self.pin, draw=None,
                              inputs=[sha256(self.raw).hexdigest()],
                              contacts=[dict(actor="reviewer", role="select", at=t)])

    def test_order_and_first_attempt(self):
        for changes in [dict(selected=self.record["frozen"]),
                        dict(selected="2019-12-31T23:59:59+00:00"), dict(contacts=[]),
                        dict(freeze="old"), dict(inputs=[]), dict(draw="not-this-draw"),
                        dict(contacts=[dict(self.selection["contacts"][0], role="developer")])]:
            with self.assertRaises(ValueError):
                study.register(self.path, dict(self.selection, **changes))
        key = study.register(self.path, self.selection)
        with self.assertRaises(FileExistsError):
            study.register(self.path, self.selection)
        with self.assertRaisesRegex(ValueError, "selection or plan drift"):
            study.run(self.path, self.pin, [], self.path/"bad")
        with self.assertRaisesRegex(ValueError, "changed task count"):
            study.run(self.path, key, [], self.path/"truncated")

    def test_all_failures_remain_and_replay(self):
        files = [self.path/f"input{i}" for i in range(4)]
        files[0].write_bytes(self.raw)
        files[1].write_bytes(b"changed")
        files[2].write_bytes(b"{}")
        hashes = self.selection["inputs"]*2+[sha256(b"{}").hexdigest(), "0"*64]
        key = study.register(self.path, dict(self.selection, inputs=hashes))
        first = self.path/"first"
        with patch.object(study, "build", return_value="test"):
            self.assertEqual(study.run(self.path, key, files, first), 2)
            row = load(first/"report.json")
            self.assertEqual([r["reason"] for r in row["rows"]],
                             ["prior_exposure", "commitment_mismatch", "E_MISSING", "FileNotFoundError"])
            self.assertEqual(row["denominator"], 4)
            self.assertEqual(row["classification"], "unattested")
            with self.assertRaises(FileExistsError):
                study.run(self.path, key, files, first)
            with self.assertRaisesRegex(ValueError, "changed replay"):
                study.run(self.path, key, files, self.path/"replay", "wrong")

    def test_commitment_and_alias(self):
        seen = set()
        model, _, _ = study.admit(self.raw, self.selection["inputs"][0], seen)
        model["objective"].reverse()
        model["variables"][0]["name"] = "alias"
        alias = agent.encode(dict(model=model, ratio=2))
        with self.assertRaisesRegex(ValueError, "prior_exposure"):
            study.admit(alias, sha256(alias).hexdigest(), seen)
        with self.assertRaises(Diagnostic):
            agent.parse(agent.encode(dict(model=model, ratio=1, answer=[0, 1, 2])))
        with self.assertRaises(Diagnostic):
            agent.parse(b'{"model": {}, "model": {}}')

    def test_carry_over(self):
        prior = self.path/"prior.json"
        history = dict(exposure=["old-family"])
        study.save(prior, history)
        with self.assertRaisesRegex(ValueError, "exposure history"):
            study.freeze(self.path/"bad", [(prior, "wrong")])
        study.freeze(self.path/"next", [(prior, study.stamp(history))])
        self.assertIn("old-family", load(self.path/"next/freeze.json")["exposure"])


class Transfer(TestCase):
    @classmethod
    def setUpClass(cls):
        study.build()
        cls.model, cls.factor = agent.parse(study.draw("regression", 4))
        cls.history, cls.state = agent.propose(cls.model, "refine", study.BUDGET)

    def audit(self, history):
        source, names = agent.render(self.model, self.factor, history)
        self.assertNotIn("box ", source)
        return kernel.audited_module(kernel.ROOT, source, names)

    def test_end_to_end(self):
        self.assertEqual(self.state, "candidate")
        self.assertGreater(len(self.history), 2)
        status, axioms, log = self.audit(self.history)
        self.assertEqual(status, "accepted", log[:1000])
        self.assertIn("progress1", axioms)
        with patch.object(agent.semantics, "points", side_effect=AssertionError):
            _, state = agent.propose(self.model, "full", study.BUDGET)
            self.assertEqual(state, "candidate")
            self.assertEqual(agent.propose(self.model, "refine", 0)[1], "timeout")

    def test_wrong_cut_and_feasible_but_expensive(self):
        wrong = deepcopy(self.history)
        wrong[0]["point"] = wrong[-1]["point"]
        status, axioms, log = self.audit(wrong)
        self.assertNotEqual(status, "accepted")
        self.assertIn("sorryAx", axioms["cut0"], log[:1000])
        wrong = deepcopy(self.history)
        point = [500]*4
        failed, cost = agent.semantics.source_value(self.model, point)
        self.assertFalse(failed)
        wrong[-1].update(point=point, cost=cost)
        status, axioms, log = self.audit(wrong)
        self.assertNotEqual(status, "accepted")
        self.assertIn("sorryAx", axioms["solution"], log[:1000])

    def test_open_arithmetic_reuses_the_same_claim(self):
        # The third internal draw exposed an incomplete arithmetic tactic.
        raw = study.draw("feac7d65c1c3945287866dc3bf38a26e", 5)
        model, factor = agent.parse(raw)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"retry"
            result = study.trial(model, factor, "refine", path)
            self.assertEqual([a["status"] for a in result["attempts"]], ["open", "accepted"])
            first = path.with_suffix(".omega.lean").read_text()
            second = path.with_suffix(".grind.lean").read_text()
            self.assertEqual(first.replace("<;> omega", "<;> grind"), second)
            self.assertEqual(result["status"], "accepted")
            self.assertIn(study.transfer.family(model), study.policy()["training"])
