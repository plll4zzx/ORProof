"""P7-01. One symbolic problem, two programs, no extra trusted graph operations."""
from copy import deepcopy
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import explore, replay, run
from formal import kernel, vector
from tests.p7.preferences import candidates, study
from tests.p7.unweighted import D, EXACT, LIB, MATCH, MODEL, ROOT, SEARCH, TEXT, TWICE, compile_source, inputs, sweep


class Unweighted(TestCase):
    def test_search_preferred_runs_with_universal_proofs(self):
        result = study()
        self.assertEqual(result["frozen"]["status"], "unchanged")
        self.assertEqual(result["general_dominance"], "open")
        decision, evaluation = result["decision"], result["evaluation"]
        self.assertEqual(len(decision["training"]), 76)
        self.assertEqual(decision["winner"], "adjacent")
        self.assertEqual(evaluation["selection"], decision["id"])
        self.assertEqual([evaluation[k] for k in ("better", "equal", "worse")], [27, 35, 2])
        self.assertGreater(evaluation["selected"]["reads"], evaluation["baseline"]["reads"])
        self.assertEqual([evaluation[k]["objective"] for k in ("baseline", "selected")], [310, 260])
        for a, b in evaluation["trials"]:
            self.assertEqual(a["instance"], b["instance"])
            self.assertNotIn(a["instance"], decision["training"])
        self.assertEqual(len(set(decision["programs"].values())), 4)
        path = MODEL.bind(load(D/"path.json")).id
        for name, record in result["candidates"].items():
            proof = record["proof"]
            self.assertEqual(proof["program_theorem"], "proved")
            self.assertEqual(proof["graph"]["scope"]["program"], decision["programs"][name])
            self.assertEqual(proof["trust"]["selector"], "all_allowed_actions")
            row, = (r for r in record["trials"] if r["instance"] == path)
            self.assertEqual(row["objective"], 2 if name in ("adjacent", "center") else 4)

    def test_score_edit_keeps_preservation_but_invalidates_saved_scope(self):
        old, _ = vector.generate(MATCH, TWICE, LIB)
        for name, revision in candidates():
            if name == "first":
                continue
            new, _ = vector.generate(revision.program, TWICE, LIB)
            self.assertEqual(old["scope"]["library"], new["scope"]["library"])
            for graph in (old, new):
                self.assertIn("vectorPreserve", [n["name"] for n in graph["nodes"]])
            self.assertEqual([n["formula"] for n in old["nodes"]], [n["formula"] for n in new["nodes"]])
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                vector.verify(revision.program, TWICE, LIB, old)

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
        self.assertEqual(proof["scalar_diagnostic"]["code"], "E_ENCODING")
        self.assertEqual(proof["program_translation"], "trusted")
        self.assertEqual(proof["implementation_refinement"], "open")
        self.assertEqual(report["family"], dict(exact="open", matching="proved"))
        program = proof["program"]
        self.assertEqual(program["graph"]["scope"]["subject"], report["matching"])
        self.assertEqual(program["graph"]["scope"]["library"]["p7/Matching.lean"], proof["digest"])
        self.assertEqual(len(program["axioms"]), 8)
        self.assertIn("checkedVector", program["axioms"])
        self.assertNotIn("sorryAx", str(program["axioms"]))
        self.assertEqual(program["receipt"]["translations"]["python_to_lean"], "open")

    def test_wrong_update_or_stronger_bound_cannot_use_matching_rules(self):
        bad = compile_source(TEXT.replace("selected[right[edge]] = 1", "selected[right[edge]] = 0"))
        graph, _ = vector.generate(MATCH, TWICE, LIB)
        for program, task in ((bad, TWICE), (MATCH, EXACT)):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                vector.verify(program, task, LIB, graph)
            fresh = vector.verify(program, task, LIB)
            self.assertEqual(fresh["program_theorem"], "open")
            self.assertTrue(fresh["library_errors"], fresh.get("log"))
            self.assertEqual(fresh["library_errors"][0]["file"], "p7/Link.lean")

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
        self.assertEqual(vector.verify(bad, TWICE, LIB)["program_theorem"], "open")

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
