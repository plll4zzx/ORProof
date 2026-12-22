"""All arithmetic and machine proofs below use the same reviewed Lean tactics."""
from itertools import product
from unittest import TestCase

from core.math import load
from core.program import run
from formal import family_graph as graph, kernel
from frontends import family_evidence as evidence, task
from tests.p7.unweighted import PIN, ROOT

EXAMPLES = ROOT/"examples/p7"
LOCATION = EXAMPLES/"location"
PINS = {
    "Location": "c6cac2473e0663115cb9621148195b09eeabfbfd30e5c21c54e4eb00add55adf",
    "Priority": "8b68876ce04aeacb2509abe624265d78dab275289a14f882df0614d46e7246ae",
    "Secondary": "33e4a4c021c2a392753e539e68d1f9166c0ce13f5486b3c95c02fc8e1f3d0c6f",
    "Center": "3c09837aa8a66ef8dffc2ddfa688622e1eb0aca8f1bc1048ba831fa0b4d45074",
}
PREFIX = "ORProof.Auto."


def review(profile, path, changes=None):
    edits = changes.read_text(encoding="utf8") if changes else None
    report, _ = evidence.review(path.read_text(encoding="utf8"), edits, PIN, profile+"Auto.json", PINS[profile])
    return report


def execute(current, a, b):
    instance = current.instance.problem.bind({"a":a, "b":b})
    return run(current.revision.program, current.analysis, instance)


class StackProof(TestCase):
    def check_proved(self, row, kind):
        self.assertEqual(row["status"], "proved")
        self.assertEqual(row["theorem"], PREFIX+kind)
        self.assertEqual(row["dependencies"][row["theorem"]],
                         [PREFIX+k for k in ("complete", "advance", "finish")])
        self.assertEqual(row["runtime_refinement"], "open")
        self.assertEqual(row["acceptance"], "open")
        self.assertNotIn("budget", {n["kind"] for n in row["goals"].values() if "family" in n})
        self.assertTrue(all(set(ax) <= kernel.APPROVED_AXIOMS for ax in row["axioms"].values()))

    def test_same_proof_library_handles_opposite_guarantees_and_multiple_decisions(self):
        profiles = [graph.package(k+"Auto.json", pin)[0] for k,pin in PINS.items()]
        self.assertTrue(all(p["proof"] == profiles[0]["proof"] for p in profiles))
        self.assertEqual(profiles[0]["source"], profiles[2]["source"])
        self.assertEqual(profiles[1]["source"], profiles[3]["source"])
        for profile,kind in [("Location","sourceRatio"), ("Priority","sourceOptimal"), ("Secondary","sourceRatio")]:
            with self.subTest(profile=profile):
                result = review(profile, EXAMPLES/profile.lower()/"task.json")
                self.check_proved(result["revisions"][0], kind)
                self.assertEqual(result["task"]["proof"]["status"], "proved")

    def test_unvisited_branch_may_preserve_quality_break_it_or_violate_a_postcondition(self):
        report = review("Location", LOCATION/"branch-task.json", LOCATION/"branch-changes.json")
        rows = report["revisions"]
        self.assertEqual([r["status"] for r in rows], ["proved","proved","open","open"])
        self.assertTrue(all(h["same_instance_claim"] and h["prior_exit"]["status"] == "proved"
                            for h in report["task"]["history"]))
        self.assertEqual(report["task"]["proof"]["point"], {"x":1})
        self.assertEqual(len({r["approximation"]["statement"] for r in rows}), 1)
        self.assertEqual(len({r["approximation"]["obligation"] for r in rows}), 4)
        self.assertEqual([r["revision"] for r in rows[:-1]], [r["parent"] for r in rows[1:]])
        for row in rows[:2]:
            self.check_proved(row, "sourceRatio")
        for row in rows[2:]:
            self.assertEqual(row["failed_declarations"], [PREFIX+"sourceRatio"])
            self.assertFalse(any("family" in g for g in row["goals"].values()))
        c = task.compile_task(ROOT, load(LOCATION/"branch-task.json"))
        outputs = [execute(c,8,8)]
        for edit in load(LOCATION/"branch-changes.json"):
            c = c.revise(edit)
            outputs.append(execute(c,8,8))
        self.assertEqual([r["output"]["point"]["x"] for r in outputs[:3]], [7,6,5])
        self.assertEqual([r["status"] for r in outputs],
                         ["execution_checked","execution_checked","counterexample","execution_error"])
        self.assertEqual(outputs[-1]["diagnostic"]["code"], "E_POST")
        self.assertEqual(execute(c,7,7)["diagnostic"]["code"], "E_POST")

    def test_exact_minimax_and_early_stop_share_sample_and_proof_code(self):
        paths = [LOCATION/name for name in ("center-task.json","early-task.json")]
        good, early = [review("Center", path) for path in paths]
        for report in (good,early):
            self.assertEqual(report["task"]["proof"]["status"], "proved")
            self.assertEqual(report["task"]["proof"]["point"], {"x":4})
        left, right = good["revisions"][0], early["revisions"][0]
        self.check_proved(left, "sourceOptimal")
        self.assertEqual(right["status"], "open")
        self.assertEqual(right["failed_declarations"], [PREFIX+"sourceOptimal"])
        self.assertEqual(left["optimality"]["statement"], right["optimality"]["statement"])
        self.assertNotEqual(left["optimality"]["obligation"], right["optimality"]["obligation"])
        center, capped = [task.compile_task(ROOT, load(path)) for path in paths]
        for a,b in product(range(-2,10),repeat=2):
            scores = [max(abs(a-x),abs(b-x)) for x in range(8)]
            best = min(scores)
            self.assertEqual(execute(center,a,b)["output"]["point"]["x"], scores.index(best))
            result = execute(capped,a,b)
            self.assertEqual(result["status"],
                             "execution_checked" if min(scores[:7]) == best else "counterexample")

    def test_loop_coverage_and_insufficient_proof_search(self):
        path = LOCATION/"loop-task.json"
        current = task.compile_task(ROOT, load(path))
        result = review("Location", path)
        self.check_proved(result["revisions"][0], "sourceRatio")
        execution = result["task"]["execution"]
        self.assertEqual(len(execution["trace"]), 5)
        # Eight rounds exceed the sample path but cannot cover all inputs.
        bundle = graph.package("LocationAuto.json", PINS["Location"])
        source = graph.generate(bundle, current, execution)
        self.assertEqual(source.count("stack_linear 28"), 1)
        short = source.replace("stack_linear 28", "stack_linear 8")
        status, axioms, log = kernel.audited_module(kernel.ROOT, short, bundle[0]["declarations"])
        self.assertNotEqual(status, "accepted")
        self.assertIn("proof search exhausted", log)
        self.assertIn("sorryAx", axioms[PREFIX+"sourceRatio"])
        self.assertEqual(axioms[PREFIX+"checked"], [])

    def test_direct_branch_and_walk_have_different_paths_and_same_projection(self):
        cases = [task.compile_task(ROOT, load(LOCATION/name))
                 for name in ("task.json","branch-task.json","loop-task.json")]
        lengths = [set() for _ in cases]
        coords = [-10**9,*range(-2,10),10**9]
        for a,b in product(coords,repeat=2):
            radius = [max(abs(a-x),abs(b-x)) for x in range(8)]
            for current,counts in zip(cases,lengths):
                execution = execute(current,a,b)
                self.assertEqual(execution["status"], "execution_checked")
                x = execution["output"]["point"]["x"]
                self.assertEqual(x,min(range(8),key=lambda t:abs(a-t)))
                self.assertLessEqual(radius[x],2*min(radius))
                counts.add(len(execution["trace"]))
        self.assertEqual(lengths, [{1},{4,5},set(range(3,18,2))])
