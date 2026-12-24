"""Cross-task choices plus one broken obligation per extension."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.math import identity, load
from formal import kernel
from tests.p7 import m4_extensions as study


class Extensions(TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)/"trial"
        plan = study.plan()
        cls.receipt = study.run(identity(study.SCHEMA, plan), cls.work)
        cls.report = load(cls.work/"report.json")

    def test_research(self):
        self.assertEqual(self.receipt, identity(study.SCHEMA+".report", self.report))
        choices = self.report["choices"]
        self.assertEqual(choices["primal"]["witness"], "b")
        self.assertEqual(choices["freeMinimum"]["witness"], "a")
        self.assertEqual(choices["direct"]["witness"], "d")
        self.assertEqual(choices["revisedLaw"]["witness"], "h")
        self.assertEqual(choices["dispatch"]["witness"], "n")
        self.assertIn("sq_nonneg", choices["quartic"]["tactic"])
        self.assertIn("rcases", choices["outerIntervals"]["tactic"])
        self.assertEqual(set(self.report["search"]["axioms"]), set(self.report["proof"]["axioms"]))
        proof = (self.work/"Proof.lean").read_text(encoding="utf8")
        self.assertNotIn("PICK ", proof)
        self.assertIn("def choose_dispatch (n : ℤ)", proof)
        self.assertNotIn(study.HOLE, proof)

    def test_seven_broken_goals(self):
        changes = [
            ("restricted", "(hx : 0 ≤ x)", "(hx : x ≤ 0)"),
            ("primal", "(q-a)^2 ≤ (x-a)^2", "-(q-a)^2 ≤ -(x-a)^2"),
            ("mass", "q = 2/3", "q = 1/3"),
            ("direct", "9*q + 4*max", "9*q + 1 + 4*max"),
            ("dispatch", "≤ 2*n := by", "< 2*n := by"),
            ("efficientSplit", "2*j ≤ 2*i", "2*j ≤ 2*i + 2"),
            ("replenish", "d ≤ s+q", "d < s+q"),
            ("missedVisit", "window 3 3 1 5", "window 4 3 1 5"),
        ]
        text = study.GOALS.read_text(encoding="utf8")
        for name, old, new in changes:
            left, right = text.split("theorem "+name+" ")
            self.assertIn(old, right.split(study.HOLE)[0])
            text = left+"theorem "+name+" "+right.replace(old, new, 1)
        source, names, _ = study.render(text)
        status, axioms, log = kernel.audited_module(study.BRIDGE, source, names)
        self.assertNotEqual(status, "accepted")
        self.assertEqual(log.count("error: no proposal"), len(changes), log[:1500])
        self.assertEqual({n for n, deps in axioms.items() if "sorryAx" in deps},
                         {n for n, _, _ in changes}, log[:1500])

    def test_reject_drift(self):
        with self.assertRaisesRegex(ValueError, "plan drift"):
            study.run("stale", self.work/"stale")
        for trace in ("", "PICK a 0\nPICK a 0", "PICK a 1", "PICK b 0"):
            with self.assertRaises(ValueError):
                study.picks(trace, {"a": [None]})
        log = (self.work/"Proof.log").read_text(encoding="utf8")
        for bad in (log.replace("SCALE ", "missing ", 1), log.replace("original -", "original 1", 1)):
            with self.assertRaises(ValueError):
                study.observations(bad)

    def test_rename_and_visibility(self):
        statement = "(u v : ℤ) : ∃ q : ℤ, ∀ future : ℤ, q ≤ future"
        choices = list(study.proposals(statement, []))
        self.assertIn("min u v", {expr for expr, _ in choices})
        self.assertFalse(any("future" in expr for expr, _ in choices))
