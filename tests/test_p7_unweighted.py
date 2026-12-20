"""P7-01. One symbolic problem, two programs, no extra trusted graph operations."""
from copy import deepcopy
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import explore, replay, run
from formal import kernel
from tests.p7.unweighted import D, EXACT, MATCH, MODEL, ROOT, SEARCH, TEXT, TWICE, compile_source, inputs, sweep


class Unweighted(TestCase):
    def test_exact_and_matching_all_graphs_against_frozen_oracle(self):
        report = sweep()
        self.assertEqual(report["frozen"]["status"], "unchanged")
        self.assertEqual(report["graphs"], 1100)
        self.assertEqual(report["assignments"], 33867)
        self.assertEqual(report["paths"], 8531)
        self.assertEqual(report["strategy_sensitive"], 400)
        proof = report["mathematics"]
        self.assertEqual(proof["status"], "accepted")
        self.assertIn("Matching.allChoices", proof["axioms"])
        self.assertNotIn("sorryAx", str(proof["axioms"]))
        self.assertEqual(proof["program_translation"], "open")
        self.assertEqual(report["family"], "open")

    def test_symbolic_edges_and_invalid_inputs(self):
        self.assertEqual(EXACT.contract.problem.id, TWICE.contract.problem.id)
        self.assertEqual(SEARCH.problem, MATCH.problem)
        self.assertEqual(len(MODEL.constraints), 1)
        for n, edges in [(2, ((0, 2),)), (2, ((0, 0),)), (2, ((1, 0),)), (3, ((0, 2), (0, 1), (0, 2)))]:
            with self.assertRaisesRegex(Diagnostic, "E_ASSUMPTION"):
                MODEL.bind(inputs(n, edges))
        reordered = MODEL.bind(inputs(4, ((1, 2), (2, 3), (0, 1))))
        self.assertEqual(run(MATCH, TWICE, reordered)["exit"]["objective"], 2)
        self.assertEqual(run(SEARCH, EXACT, MODEL.bind(inputs(0, ())))["exit"]["objective"], 0)

    def test_bad_guard_repeats_edge_and_breaks_rank(self):
        instance = MODEL.bind(load(D/"path.json"))
        bad = compile_source(TEXT.replace("selected[left[edge]] + selected[right[edge]] == 0", "0 == 0"))
        record = run(bad, TWICE, instance)
        self.assertEqual(record["actions"], [0, 0])
        self.assertEqual(record["diagnostic"]["code"], "E_RANK")
        self.assertEqual(record["diagnostic"]["expected"][1], record["diagnostic"]["actual"])
        self.assertEqual(replay(bad, TWICE, instance, record), record)
        with self.assertRaisesRegex(Diagnostic, "E_ACTION"):
            replay(MATCH, TWICE, instance, record)

    def test_incomplete_paths_and_altered_tree_stay_unverified(self):
        instance = MODEL.bind(load(D/"path.json"))
        cut = explore(MATCH, TWICE, instance, paths=1)
        self.assertEqual(cut["coverage"], "open")
        self.assertTrue(cut["frontier"])
        exact = deepcopy(run(SEARCH, EXACT, instance))
        exact["output"]["certificate"] = {}
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            replay(SEARCH, EXACT, instance, exact)

    def test_mathematical_step_missing_endpoint_fails_lean(self):
        source = (ROOT/"library/p7/Matching.lean").read_text(encoding="utf8")
        broken = source.replace("put (put s (g.left e) 1) (g.right e) 1", "put s (g.left e) 1")
        self.assertNotEqual(source, broken)
        kernel.build(kernel.ROOT)
        status, axioms, _ = kernel.check_module(kernel.ROOT, broken,
            ["Matching."+x for x in ("gain", "keep", "enabled", "rules", "allChoices")])
        self.assertNotEqual(status, "accepted")
        self.assertIn("sorryAx", axioms["Matching.allChoices"])
