"""Transfer the scheduling proof to all executions of the original typed program."""
from collections import Counter
from copy import deepcopy
from itertools import product
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import explore, run
from core.wire import MODULE
from formal import family_goal, family_graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT
from tests.test_family_goal import change

TASK = ROOT/"examples/p7/schedule/task.json"
PROFILE = "ScheduleFamily.json"
APPROVED = "3eda4699046064998d4f10150c6bba984f27cfc591cc067a3033e2b73cda97d5"
NS = "ORProof.ScheduleStack."


class SchedulePlacement(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = MODULE.read(TASK, "/task")
        cls.manifest = load(TASK)
        cls.current, cls.docs = family_evidence.snapshot(cls.manifest, [])
        cls.bundle = family_graph.package(PROFILE, APPROVED)
        cls.args = cls.raw, None, PIN, PROFILE, APPROVED
        cls.report, cls.digest = family_evidence.review(*cls.args)

    def test_all_paths_from_original_contract_and_program(self):
        g, = self.report["revisions"]
        self.assertEqual(g["status"], "proved")
        self.assertEqual(g["runtime_refinement"], "open")
        self.assertEqual(g["family_paths"], "all")
        self.assertEqual(g["execution_scope"], "preferred_path")
        self.assertEqual(self.report["acceptance"], "open")
        self.assertEqual(g["approximation"], family_goal.preview(self.current)["approximation"])
        self.assertEqual(g["theorem"], NS+"sourceRatio")
        closure = g["dependencies"][g["theorem"]]
        self.assertEqual(g["dependencies"][NS+"checked"], ["ORProof.StackPaths.certified", NS+"translation"])
        self.assertNotIn(NS+"checked", closure)
        groups = {
            "AllActions": "choose simulateAll fork witness",
            "ScheduleStack": "selectionFromStart empty reorder push pop callLeast domain save guarantee costEq",
            "Indexed": "frontLt positionFront frontPosition",
            "Allocation": "reference packSound scanSound advance advanceLedger capacity monotone carried remaining record finish",
        }
        for group, names in groups.items():
            for name in names.split():
                self.assertIn("ORProof."+group+"."+name, closure)
        aspects = {v["kind"]:v["family"]["aspect"] for v in g["goals"].values() if "family" in v}
        self.assertEqual(aspects, dict(termination="finite_tree", exit_coverage="all_legal_paths",
                                       feasibility="feasible_answer", quality="multiplicative_ratio",
                                       reference_validity="nonnegative_lower"))

    def test_replay_rejects_cross_version_and_false_path_scope(self):
        altered = deepcopy(self.report)
        altered["revisions"][0]["family_paths"] = "preferred"
        with self.assertRaises(Diagnostic):
            family_evidence.review(*self.args, saved=altered, expected=self.digest)
        with self.assertRaises(Diagnostic):
            family_evidence.review(self.raw+"\n", *self.args[1:], saved=self.report, expected=self.digest)
        with self.assertRaises(Diagnostic):
            family_graph.package(PROFILE, "0"*64)
        profile, target, pieces = self.bundle
        with self.assertRaises(Diagnostic):
            family_graph.generate((dict(profile, schema="orproof.stack-family.v2"), target, pieces),
                                  self.current, self.report["task"]["execution"])

    def test_raw_bound_and_legal_paths_cannot_be_changed(self):
        for edit in (lambda c:c.update(actions="fixed"),
                     lambda c:c["guarantees"][0]["bound"][1].__setitem__(-1, 1),
                     lambda c:c["guarantees"][0]["bound"][2].__setitem__(-1, 0),
                     lambda c:c["guarantees"][0]["bound"][2].__setitem__(-1, 3),
                     lambda c:c["guarantees"][0].update(amount=1)):
            with self.subTest(edit=edit), self.assertRaises(Diagnostic):
                family_goal.preview(change(self.current, "contract", edit))

    def test_wrong_code_cannot_reuse_theorem_even_with_same_default_answer(self):
        for old, new, root in (
            ("if i <= first", "if i < first", "reorder"),
            ("return a", "return b", "callLeast"),
            ("== best prefer", "== best and (machine == 0 or load[1] < load[0]) prefer", "takeStep"),
            ("plan[j]", "plan[i]", "save"),
            ("+ p[j]", "+ p[i]", "save"),
        ):
            with self.subTest(edit=new):
                self.assertEqual(self.docs["program"].count(old), 1)
                source = self.docs["program"].replace(old, new)
                manifest = deepcopy(self.manifest)
                manifest["imports"]["program"]["sha256"] = kernel.digest(source)
                c = task.compile_task(None, manifest, documents=dict(self.docs, program=source))
                e = run(c.revision.program, c.analysis, c.instance)
                if root == "takeStep":
                    original = self.report["task"]["execution"]
                    self.assertEqual(original["actions"], e["actions"])
                    self.assertEqual(original["output"]["point"], e["output"]["point"])
                mod = family_graph.generate(self.bundle, c, e)
                status, axioms, log = kernel.audited_module(kernel.ROOT, mod, self.bundle[0]["declarations"])
                self.assertEqual(status, "open", log[-1200:])
                self.assertEqual(axioms[NS+"translation"], [])
                self.assertNotIn("sorryAx", axioms[NS+"checked"])
                for name in (root, "sourceRatio"):
                    self.assertIn("sorryAx", axioms[NS+name], log[-1200:])

    def test_all_binary_assignments_against_small_host_runs(self):
        # Filter complete assignments by the least-load condition at every
        # prefix. This never calls the program's selection or update logic.
        program = self.current.revision.program
        model = self.current.instance.problem
        for n in range(5):
            for p in product(range(4), repeat=n):
                case = model.bind(dict(n=n, p=list(p)))
                bound = max(max(p, default=0), (sum(p)+1)//2)
                first = next((i for i,w in enumerate(p) if 3*w > 2*bound), 0)
                order = sorted(range(n), key=lambda i:i != first)
                expected = Counter()
                for m in product((0,1), repeat=n):
                    cost = max(sum(w for w,a in zip(p, m) if a == b) for b in (0,1))
                    self.assertLessEqual(bound, cost)
                    if all(sum(p[i] for i in order[:t] if m[i] == m[j]) * 2 <=
                           sum(p[i] for i in order[:t]) for t,j in enumerate(order)):
                        self.assertLessEqual(3*cost, 4*bound)
                        expected[tuple(m[i] for i in order), m, cost] += 1
                tree = explore(program, self.current.analysis, case)
                self.assertEqual(tree["status"], "instance_checked")
                actual = Counter((tuple(e["actions"]), tuple(e["output"]["point"]["m"]), e["exit"]["objective"])
                                 for e in tree["executions"])
                self.assertEqual(actual, expected, p)
