"""P5-04. Evidence for a different route must still reach the unmodified goal."""
from argparse import Namespace
from copy import deepcopy
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.contracts import check_exit, declare_contract
from core.math import Diagnostic, load
from core.search.relaxation import derive
from core.synthesis.research import Proposal, Research, replay
from formal.kernel import ROOT, check_module
from formal.relaxation import verify_ratio
from frontends.research import EXAMPLES, inspect
from library.cover_research import problem, search

DATA = load(EXAMPLES / "triangle.json")
ROUTES = load(EXAMPLES / "routes.json")


def node(report, name):
    return report["nodes"]["apply/" + name]


class CoverResearch(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.both = search(DATA, ROUTES)

    def test_two_original_proofs(self):
        report = self.both
        self.assertEqual(report["goals"]["original"]["selected"], "apply/round.0")
        self.assertEqual(report["attempts"].count("weights"), 1)
        self.assertEqual(report["spent"], 14)
        instance = problem(DATA)
        contract = declare_contract(instance.problem, report["task"]["specification"], [instance])
        for name, value in (("round.0", [9, 2]), ("dual.1", [5, 2])):
            route = node(report, name)
            candidate = route["evidence"]
            self.assertEqual(route["status"], "proved")
            self.assertEqual(candidate["contract"], contract.id)
            self.assertEqual(candidate["cost"], {"rat": value})
            execution = node(report, name + ".run")["evidence"]["execution"]
            self.assertEqual(execution["status"], "execution_checked")
            self.assertEqual(execution["output"]["point"], candidate["answer"])
            self.assertEqual(execution["exit"]["contract"], contract.id)
            proof = candidate["kernel"]
            self.assertEqual(proof["scope"], "instance")
            self.assertIn("checkedOriginal", proof["axioms"])
            self.assertEqual("tightLP" in proof["axioms"], name == "round.0")
            self.assertEqual(check_exit(contract, instance, dict(kind="solution", point=candidate["answer"]))[
                "status"], "exit_checked")

    def test_withdrawal_rechecks_original(self):
        with patch("library.cover_research.verify_ratio", wraps=verify_ratio) as kernel:
            report = search(DATA, ROUTES, withdraw=["round.0.optimal"])
        kernel.assert_called_once()
        self.assertEqual(kernel.call_args.args[0].id, self.both["task"]["instance"])
        self.assertEqual(kernel.call_args.args[2:], (dict(x=[1, 1, 0]), 2))
        self.assertEqual(report["goals"]["original"]["selected"], "apply/dual.1")
        self.assertEqual(node(report, "round.0")["status"], "blocked")
        self.assertEqual(node(report, "round.0.bound")["status"], "proved")
        self.assertEqual(node(report, "dual.1")["id"], node(self.both, "dual.1")["id"])
        self.assertNotEqual(report["goals"]["original"]["id"], self.both["goals"]["original"]["id"])
        self.assertEqual(report["task"], self.both["task"])
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            replay(self.both, report)

    def test_broken_lemmas_keep_only_bounds(self):
        report = search(DATA, ROUTES, withdraw=["round.0.lemma", "dual.1.recovery"])
        self.assertEqual(report["status"], "open")
        self.assertIsNone(report["result"])
        for name in ("round.0", "dual.1"):
            self.assertEqual(node(report, name + ".bound")["status"], "proved")
            self.assertEqual(node(report, name)["status"], "blocked")

    def test_bad_primal_threshold_model_and_lemma(self):
        base = ROUTES[0]
        for change, key in ((dict(model="fake"), "model"), (dict(lemma="tight_endpoints"), "lemma"),
                            (dict(threshold=1), "run"),
                            (dict(witness=dict(base["witness"], primal=[1, 1, 1])), "optimal"),
                            (dict(witness=dict(base["witness"], dual=[100]*6)), "bound")):
            with self.subTest(key=key):
                report = search(DATA, [dict(base, **change)])
                self.assertEqual(report["status"], "open")
                self.assertEqual(node(report, "round.0." + key)["status"], "rejected")
                if key == "optimal":
                    self.assertEqual(node(report, "round.0.bound")["status"], "proved")

    def test_agent_proposals_are_data(self):
        for edit in (dict(status="proved"), dict(factor=10), dict(check="accept"), dict(origin="human")):
            with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
                search(DATA, [dict(ROUTES[1], **edit)], origin="agent")
        bad = dict(ROUTES[1], order=[0, 0, 0])
        report = search(DATA, [bad, ROUTES[1]], origin="agent", budget=6)
        self.assertEqual(node(report, "dual.0.run")["status"], "rejected")
        self.assertEqual(node(report, "dual.1.recovery")["status"], "proved")
        self.assertEqual(report["proposals"]["dual.1.run"]["origin"], "agent")
        self.assertEqual(report["task"]["origin"], "human")
        self.assertEqual(report["task"]["contract"], self.both["task"]["contract"])

    def test_pending_backend_does_not_certify_route(self):
        with patch("formal.relaxation.build", side_effect=RuntimeError("offline")):
            report = search(DATA, ROUTES)
        self.assertEqual(report["status"], "unknown")
        self.assertIsNone(report["result"])
        self.assertEqual(node(report, "round.0")["evidence"]["reason"], "backend_unavailable")
        self.assertEqual(node(report, "dual.1")["status"], "unknown")

    def test_lean_rejects_stronger_ratio(self):
        proof = self.both["result"]["kernel"]
        source = proof["target_source"].replace("normalized answer ≤ 2 *", "normalized answer ≤ 1 *")
        status, _, _ = check_module(ROOT, source, proof["declarations"])
        self.assertNotEqual(status, "accepted")

    def test_subbox_cannot_certify_instance(self):
        instance = problem(DATA)
        step = derive(instance, [[1, 1], [0, 1], [0, 1]]).step(dict(dual=[0]*6))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            verify_ratio(instance, step, dict(x=[1, 1, 0]), 2)

    def test_zero_weight_and_exhaustive_crosscheck(self):
        edges = DATA["edges"]
        for weights in product([0, 1, 100], repeat=3):
            instance = problem(dict(weights=list(weights), edges=edges))
            feasible = [instance.evaluate(dict(x=x)) for x in product((0, 1), repeat=3)]
            best = min(row.objective for row in feasible if row.feasible)
            for order in permutations(range(3)):
                report = search(dict(weights=list(weights), edges=edges),
                                [dict(ROUTES[1], order=list(order))], budget=5)
                self.assertEqual(node(report, "dual.0.recovery")["status"], "proved")
                result = node(report, "dual.0.run")["evidence"]
                ev = instance.evaluate(result["answer"])
                self.assertTrue(ev.feasible)
                self.assertLessEqual(ev.objective, 2*best)
        for w, e in (([], []), ([0, 100], [[0, 1]])):
            routes = [dict(ROUTES[1], order=list(range(len(e))))]
            report = search(dict(weights=w, edges=e), routes)
            self.assertEqual(report["status"], "proved")
            self.assertEqual(report["result"]["cost"], {"rat": [0, 1]})

    def test_graph_scope(self):
        for data in (dict(DATA, weights=[1, -1, 1]), dict(DATA, edges=[[0, 1], [1, 0]]),
                     dict(DATA, edges=[[2, 2]]), dict(DATA, edges=[[0, True]])):
            with self.assertRaises(Diagnostic):
                search(data, ROUTES)

    def test_budget_resume_and_stale_prefix(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "prefix.json"
            args = Namespace(problem=EXAMPLES/"triangle.json", proposals=None, withdraw=[], budget=5,
                             full=True, resume=None, replay=None, save=path)
            old = inspect(args)
            self.assertEqual(old["frontier"], ["round.0.run", "dual.1.run"])
            self.assertEqual(old["status"], "unknown")
            args.save, args.replay = None, path
            self.assertEqual(inspect(args), old)
            args.replay, args.resume, args.budget = None, path, 8
            updated = inspect(args)
            self.assertEqual(updated["attempts"][:5], old["attempts"])
            self.assertEqual(updated["spent"], 8)
            self.assertEqual(updated["revision"], old["revision"])
            args.withdraw = ["dual.1.run"]
            with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
                inspect(args)
            forged = deepcopy(old)
            forged["status"] = "proved"
            with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
                replay(forged, old)


class ResearchGraph(TestCase):
    def graph(self):
        graph = Research(dict(root="A"))
        for g in ("a", "b"):
            graph.goal(g, "same", environment=dict(v=g), assumptions=[], scope="instance", allow=["provide_proof"])
        return graph

    def rule(self, g, deps, kind="provide_proof"):
        return Proposal(g, g, kind, {}, deps, "local", "host", 1, lambda e, d: dict(ok=True))

    def test_cycle_authority_and_dangling_premise(self):
        graph = self.graph()
        with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
            graph.register(self.rule("a", (), "change_program"))
        graph.register(self.rule("a", ("b",)))
        graph.register(self.rule("b", ("a",)))
        with self.assertRaisesRegex(Diagnostic, "E_CYCLE"):
            graph.run("a", 0, ["b"])
        graph = self.graph()
        graph.register(self.rule("a", ("missing",)))
        with self.assertRaisesRegex(Diagnostic, "E_DEPENDENCY"):
            graph.run("a", 20)

    def test_distinct_environments_do_not_share_results(self):
        graph = self.graph()
        graph.register(self.rule("a", ("b",)))
        graph.register(self.rule("b", ()))
        report = graph.run("a", 1)
        self.assertEqual(report["goals"]["a"]["status"], "unknown")
        self.assertEqual(report["goals"]["b"]["status"], "proved")
        self.assertNotEqual(report["nodes"]["goal/a"]["statement"], report["nodes"]["goal/b"]["statement"])
