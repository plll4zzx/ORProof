"""Submit the positive model and deliberate mutations to the same Lean audit."""
from copy import deepcopy
from unittest import TestCase

from core.math import load
from formal import kernel
from tests.p7 import m4_domains as domains
from tests.p7 import m4_transfer as transfer


class Domains(TestCase):
    @classmethod
    def setUpClass(cls):
        domains.build()
        cls.tasks = {key:load(transfer.PUBLIC/(key+".json")) for key in transfer.CASES}
        cls.answers = {}
        for key, task in cls.tasks.items():
            spec, _ = transfer.specification(task)
            matrix = transfer.matrix
            plan, trace = matrix.generate(spec, "structure", "full", load(matrix.gap.CATALOG), 64)
            cls.answers[key] = next(r["comparison"] for c,r in zip(plan["choices"], trace["routes"], strict=True)
                                    if c["method"] == "project_cost_and_scan")
        cls.source = domains.render(cls.tasks, cls.answers)

    def test_native_recovery(self):
        status, axioms, log = kernel.audited_module(kernel.ROOT, self.source, domains.NAMES)
        self.assertEqual(status, "accepted", log[-1500:])
        self.assertEqual(set(axioms), set(domains.NAMES))

    def reject(self, source, name):
        self.assertNotEqual(self.source, source)
        status, axioms, log = kernel.audited_module(kernel.ROOT, source, domains.NAMES)
        self.assertNotEqual(status, "accepted")
        self.assertIn("sorryAx", axioms.get("Transfer."+name, []), log[:900])

    def test_dropped_blocks_and_aliases(self):
        for before, after, claim in [
                ('("A",5),("B",2)', '("A",0),("B",2)', "Facility.facility"),
                ('def pool := paths.map column', 'def pool := (paths.take 2).map column', "Routing.pricing"),
                ('⟨"M",0,1,0⟩', '⟨"M",4,1,0⟩', "Shop.shop"),
                ('then 1 else 3', 'then 2 else 3', "Cover.rounded"),
                ('[s,l,h,s],3*s', '[s,l,h,0],3*s', "DP.balance"),
                ('Edge.mk (toString s) (toString a) (toString a)', 'Edge.mk (toString s) (toString a) "0"',
                 "DP.stock")]:
            with self.subTest(claim=claim):
                self.assertEqual(self.source.count(before), 1)
                self.reject(self.source.replace(before, after), claim)

    def test_changed_premise_or_solution(self):
        tasks = deepcopy(self.tasks)
        tasks["B07"]["model"]["scenarios"][0]["rows"][2]["rhs"] = 1
        self.reject(domains.render(tasks, self.answers), "Routing.routing")
        wrong = deepcopy(self.answers)
        wrong["B05"].update(point=[0,1,0], upper=8)
        self.reject(domains.render(self.tasks, wrong), "Facility.facility")
        tasks["B07"]["ratio"] = 2
        with self.assertRaisesRegex(ValueError, "unit ratio"):
            domains.render(tasks, self.answers)
