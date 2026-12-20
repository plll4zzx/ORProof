"""Evidence for the three M2 revision comparisons."""
from copy import deepcopy
import unittest

from checks import m2
from checks.trace import ROOT
from core.math import Diagnostic, identity, load
from formal.changes import Study, choice, compare, costs, cover
from frontends.task import compile_task


def task(name):
    return load(ROOT/"examples/tasks"/(name+".json"))


class ChangeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        study = Study()
        parent = compile_task(ROOT, task("pick-fixed"))
        cls.base, _ = study.observe(parent)
        cls.restricted, cls.work = study.observe(parent.revise(task("pick-delete")[0]))
        cls.empty, _ = study.observe(parent.revise(task("pick-empty")[0]))
        cls.all_task = compile_task(ROOT, task("pick-all"))
        cls.universal, _ = study.observe(cls.all_task)

    def test_removed_best_action(self):
        edge = compare(self.base, self.restricted)
        self.assertFalse(edge["same_selected_point"])
        self.assertEqual(self.work["reused"], edge["local"]["reusable"])
        self.assertEqual(len(self.work["rechecked"]), 6)
        proof = choice(self.restricted)["proof"]
        self.assertEqual(proof["status"], "refuted")
        self.assertEqual(proof["objective"], {"rat":[1,1]})
        self.assertEqual(proof["optimum"], {"rat":[2,1]})

    def test_no_action_has_no_evidence(self):
        self.assertEqual(self.empty["verdict"], "failed")
        self.assertIsNone(choice(self.empty)["proof"])
        self.assertTrue(any(g["kind"]=="progress_or_fallback" and g["status"]=="open"
                            for g in self.empty["local"]["goals"]))

    def test_quantifier_and_truncation(self):
        self.assertEqual(choice(self.universal)["verdict"], "proved")
        self.assertEqual(self.universal["verdict"], "refuted")
        paths = self.universal["paths"]
        for subset in (paths[:1], paths[1:], paths+paths[:1]):
            with self.assertRaises(Diagnostic):
                cover(subset, "all")
        with self.assertRaises(Diagnostic):
            cover(paths, "fixed")
        with self.assertRaises(Diagnostic):
            Study(cold=True).observe(self.all_task, paths=1)

    def test_mixed_context(self):
        for field in ("actions", "reference_ref", "units", "parent", "goal_refs"):
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                row = deepcopy(self.restricted)
                row["compiled"][field] = []
                compare(self.base, row)
        row = deepcopy(self.restricted)
        site, = self.work["reused"]
        next(g for g in row["local"]["goals"] if g["site"]==site)["theorem"] = "foreign"
        with self.assertRaises(Diagnostic):
            compare(self.base, row)

    def test_phase_count(self):
        execution = deepcopy(choice(self.base)["execution"])
        execution["counts"]["steps"] += 1
        with self.assertRaises(Diagnostic):
            costs(execution)

    def test_visibility(self):
        result = m2.information(ROOT)
        self.assertEqual(result["direct"]["diagnostic"]["code"], "E_VISIBILITY")
        self.assertFalse(result["direct"]["commitments"])

    def test_pinned_report_and_cold_result(self):
        version = {"id":"a"}
        report = dict(schema=m2.SCHEMA, version=version, acceptance="open")
        digest = identity(m2.SCHEMA, report)
        m2.check_saved(report, version, digest)
        with self.assertRaises(Diagnostic):
            m2.check_saved(report, {"id":"b"}, digest)
        with self.assertRaises(Diagnostic):
            m2.check_saved(dict(report, acceptance="complete"), version, digest)
        with self.assertRaises(Diagnostic):
            m2.combine(version, {"snapshot":self.base}, {"snapshot":self.restricted})


if __name__ == "__main__":
    unittest.main()
