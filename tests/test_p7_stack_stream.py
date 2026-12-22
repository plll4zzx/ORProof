"""Regression tests for symbolic stream induction through the ordinary family interface."""
from itertools import product
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import family_graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

BASE = ROOT / "examples/p7/regret"
FUSED = ("Regret.json", "6ef93a5b3f7d5e10536896acfe1c4ce8631f00616a35af50d6ae1fa18be4bea7")
TWO = ("RegretTwo.json", "78069f41b14d6b018d761ac71136550bbf672487dfbb0df184fde2f3ac3199ea")
PROFILES = {"fused": FUSED, "records": FUSED, "separate": TWO, "skip": FUSED}
THEOREM = "ORProof.Auto.sourceOptimal"


def source(name):
    return BASE / (name + "-task.json")


def execute(current, a, b):
    case = current.instance.problem.bind(dict(n=len(a), a=list(a), b=list(b)))
    return run(current.revision.program, current.analysis, case)


class StreamInduction(TestCase):
    def test_replacement_and_omission_have_distinct_obligations(self):
        rows = {}
        for name, profile in PROFILES.items():
            raw = source(name).read_text(encoding="utf8")
            report, digest = family_evidence.review(raw, None, PIN, *profile)
            self.assertEqual(report["task"]["proof"]["status"], "proved")
            self.assertEqual(report["acceptance"], "open")
            row, = report["revisions"]
            rows[name] = row
            self.assertEqual(row["runtime_refinement"], "open")
            if name == "skip":
                self.assertEqual(row["status"], "open")
                self.assertEqual(row["failed_declarations"], [THEOREM])
                self.assertFalse(any("family" in g for g in row["goals"].values()))
            else:
                self.assertEqual(row["status"], "proved")
                deps = row["dependencies"][THEOREM]
                for decl in ("stream", "ranked", "counted", "connectStep", "exitBranch"):
                    self.assertIn("ORProof.Auto." + decl, deps)
                self.assertEqual("ORProof.Auto.connectBranch" in deps, name != "fused")
                self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in row["axioms"].values()))
            if name == "fused":
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    family_evidence.review(source("records").read_text(encoding="utf8"), None, PIN,
                                           *profile, saved=report, expected=digest)
        for key in ("statement", "contract", "problem"):
            self.assertEqual(len({r["optimality"][key] for r in rows.values()}), 1)
        self.assertEqual(len({r["optimality"]["obligation"] for r in rows.values()}), len(rows))
        self.assertEqual(len({r["typed"] for r in rows.values()}), len(rows))

    def test_sample_cannot_justify_a_wrong_initial_state_or_rank(self):
        bundle = family_graph.package(*FUSED)
        for before, after in (("state right = 0 - 0", "state right = 1 - 0"),
                              ("decreases n - i", "decreases 4 - i")):
            with self.subTest(change=after):
                m = load(source("fused"))
                docs = {k: task.source(ROOT, k, v) for k, v in m["imports"].items()}
                self.assertEqual(docs["program"].count(before), 1)
                docs["program"] = docs["program"].replace(before, after)
                m["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
                current = task.compile_task(None, m, documents=docs)
                sample = run(current.revision.program, current.analysis, current.instance)
                self.assertEqual(sample["status"], "execution_checked")
                code = family_graph.generate(bundle, current, sample)
                status, axioms, _ = kernel.audited_module(kernel.ROOT, code, bundle[0]["declarations"])
                self.assertNotEqual(status, "accepted")
                self.assertIn("sorryAx", axioms[THEOREM])
                for name in ("checked", "translation"):
                    self.assertEqual(axioms["ORProof.Auto." + name], [])

    def test_signed_scenarios_empty_ties_and_last_observation(self):
        programs = [task.compile_task(ROOT, load(source(k))) for k in PROFILES]
        for n in range(4):
            for values in product((-3, 0, 2), repeat=2*n):
                a, b = values[:n], values[n:]
                pairs = list(zip(a, b))
                losses = [max((pair[x] - min(pair) for pair in pairs), default=0) for x in (0, 1)]
                for current in programs[:-1]:
                    row = execute(current, a, b)
                    self.assertEqual(row["status"], "execution_checked")
                    self.assertEqual(row["output"]["point"]["x"], losses.index(min(losses)), (a, b))
        for a, b in (([4], [2]), ([0]*80+[4], [0]*80+[2])):
            for current in programs[:-1]:
                self.assertEqual(execute(current, a, b)["output"]["point"]["x"], 1)
            self.assertEqual(execute(programs[-1], a, b)["status"], "counterexample")
