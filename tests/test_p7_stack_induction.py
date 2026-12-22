"""Unbounded input length, one library and one unchanged proof across guards."""
from itertools import product
from unittest import TestCase

from core.math import load
from core.program import run
from formal import family_graph as graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

BASE = ROOT/"examples/p7/tariff"
PROFILE = "TariffFamily.json"
HASH = "9ca9aaa08c0c467270457ba8ecaa3fcf31b46b74d94ec80604c4b2b91877c661"
THEOREM = "ORProof.Auto.sourceOptimal"
GUARDS = ("scan", "next", "short")


def changed(before, after):
    m = load(BASE/"scan-task.json")
    docs = {k:task.source(ROOT, k, ref) for k,ref in m["imports"].items()}
    docs["program"] = docs["program"].replace(before, after)
    m["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
    return task.compile_task(None, m, documents=docs)


def execute(current, rates):
    data = current.instance.problem.bind({"n":len(rates), "rate":list(rates)})
    return run(current.revision.program, current.analysis, data)


class StackInduction(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", *graph.MODULES).check_returncode()

    def test_equivalent_and_shortened_guards(self):
        rows = []
        for name in GUARDS:
            raw = (BASE/(name+"-task.json")).read_text(encoding="utf8")
            report, _ = family_evidence.review(raw, None, PIN, PROFILE, HASH)
            self.assertEqual(report["task"]["proof"]["status"], "proved")
            self.assertEqual(report["task"]["proof"]["point"], {"x":1})
            self.assertEqual(report["acceptance"], "open")
            rows.append(report["revisions"][0])
        self.assertEqual([r["status"] for r in rows], ["proved", "proved", "open"])
        self.assertEqual(len({r["optimality"]["statement"] for r in rows}), 1)
        self.assertEqual(len({r["optimality"]["obligation"] for r in rows}), 3)
        self.assertEqual(len({r["typed"] for r in rows}), 3)
        for row in rows[:2]:
            deps = row["dependencies"][THEOREM]
            for name in ("counted", "ranked", "via", "returning", "valueEq", "complete"):
                self.assertIn("ORProof.Auto."+name, deps)
            for name in ("observed", "loopTest", "assign", "branch"):
                self.assertIn("ORProof.Segment."+name, deps)
            self.assertEqual(row["runtime_refinement"], "open")
            self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in row["axioms"].values()))
        self.assertEqual(rows[2]["failed_declarations"], [THEOREM])
        self.assertFalse(any("family" in g for g in rows[2]["goals"].values()))

    def test_empty_signed_ties_and_long_last_period(self):
        scan, equivalent, short = [
            task.compile_task(ROOT, load(BASE/(name+"-task.json"))) for name in GUARDS]
        for n in range(5):
            for rates in product((-2, 0, 1), repeat=n):
                costs = [x*sum(rates) for x in (0, 1)]
                for current in (scan, equivalent):
                    r = execute(current, rates)
                    self.assertEqual(r["status"], "execution_checked")
                    self.assertEqual(r["output"]["point"], {"x":costs.index(min(costs))})
                    self.assertEqual(len(r["trace"]), 3*n+5)
        for rates in ([-2], [0]*96+[-4]):
            for current in (scan, equivalent):
                r = execute(current, rates)
                self.assertEqual(r["output"]["point"], {"x":1})
                self.assertEqual(len(r["trace"]), 3*len(rates)+5)
            r = execute(short, rates)
            self.assertEqual(r["output"]["point"], {"x":0})
            self.assertEqual(r["status"], "counterexample")

    def test_invariant_rank_and_step_must_hold_beyond_sample(self):
        bundle = graph.package(PROFILE, HASH)
        for before, after, rates, error in [
            ("invariant i <= n", "invariant i <= 3", [0]*4, "E_INVARIANT"),
            ("decreases n - i", "decreases 4 - i", [0]*5, "E_RANK"),
            ("total + rate[i]", "total + rate[i] - 1", [0,1], None),
        ]:
            with self.subTest(edit=after):
                current = changed(before, after)
                sample = run(current.revision.program, current.analysis, current.instance)
                self.assertEqual(sample["status"], "execution_checked")
                source = graph.generate(bundle, current, sample)
                status, axioms, _ = kernel.audited_module(kernel.ROOT, source, bundle[0]["declarations"])
                self.assertNotEqual(status, "accepted")
                self.assertIn("sorryAx", axioms[THEOREM])
                self.assertEqual(axioms["ORProof.Auto.translation"], [])
                self.assertEqual(axioms["ORProof.Auto.checked"], [])
                bad = execute(current, rates)
                if error:
                    self.assertEqual(bad["status"], "execution_error")
                    self.assertEqual(bad["diagnostic"]["code"], error)
                else:
                    self.assertEqual(bad["status"], "counterexample")
