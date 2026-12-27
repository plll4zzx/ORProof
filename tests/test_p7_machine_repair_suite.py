"""Direction screening never promotes unknown or unchanged outputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tests.p7 import machine_repair_suite as suite, machine_trial as trial
from tests.p7.machine_controls import selection


class RepairSuite(TestCase):
    def test_only_genuine_counterexamples_switch(self):
        ok = dict(status="execution_checked")
        bad = dict(status="counterexample",exit=dict(reason="infeasible_point"))
        self.assertEqual(suite.direction(bad,ok),"repair")
        self.assertEqual(suite.direction(ok,bad),"regression")
        self.assertEqual(suite.direction(bad,bad),"no_switch_observed")
        self.assertEqual(suite.direction(ok,ok),"no_switch_observed")
        for other in [dict(status="counterexample",exit=dict(reason="invariant")),dict(status="timeout")]:
            self.assertEqual(suite.direction(ok,other),"unknown")
            self.assertEqual(suite.direction(other,bad),"unknown")

    def test_unchanged_and_unknown_have_no_proof(self):
        raw,ref = selection([4,3,1])
        with TemporaryDirectory() as d:
            for src,state in [(ref["source"],"no_switch_observed"),("invalid","unknown")]:
                out = Path(d)/state
                row = suite.check(raw,[ref["source"],src],out)
                self.assertEqual(row["screening"],state)
                self.assertIsNone(row["certified"])
                self.assertFalse((out/"initial").exists())

    def test_reject_duplicate_and_changed_model(self):
        raw,ref = selection([2,6,5,2])
        with TemporaryDirectory() as d:
            base = Path(d)
            folder = base/"prior"
            folder.mkdir()
            parent = dict(model=trial.packing.digest(raw),protocol=trial.protocol(),
                          submission=ref,contract="optimal",parent=None)
            request = dict(contract="repair",protocol=suite.repair.protocol(),model=parent["model"],
                           parent=trial.digest(parent),guarantee="upper",submission=ref)
            trial.write(base/"request.json",trial.encoded(request))
            trial.write(folder/"request.json",trial.encoded(parent))
            model = folder/"input.mps"
            trial.write(model,raw)
            with self.assertRaisesRegex(ValueError,"distinct models"):
                suite.run(base,trial.digest(request),[model],base/"out")
            model.write_bytes(raw+b" ")
            with self.assertRaisesRegex(ValueError,"changed input"):
                suite.run(base,trial.digest(request),[model],base/"out")
