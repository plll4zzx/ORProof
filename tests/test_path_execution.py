"""Cross-check family coverage and exact block traces against the scalar interpreter."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core.agent_worker import _case, bind
from core.analysis.path_execution import observe, outcome
from core.math import Diagnostic, identity
from core.program.draft import compile_draft
from core.program.runtime import run
from formal import kernel, path_execution as proof
from formal.path_goals import Generator
from frontends import path_execution as cli
from frontends.program_text import parse
from tests.test_obligations import BASE, FOLDER, GUARD, PREFER_TWO, SPEC

LIMITS = dict(paths=64, fuel=1000, limit=1000)


def capture(source, spec=SPEC):
    task, cases = bind(spec)
    program = compile_draft(task.contract.problem, parse(source)[0])
    g = Generator(program, task)
    machine = proof.Machine(g.proc, g.head, task.contract.problem.params)
    review = [_case(task, program, case, data, LIMITS) for case, data in zip(cases, spec["data"])]
    rows = observe(program, task, cases, review, g.head, machine.width, machine.writes, LIMITS)
    return program, task, cases, rows


def choices(path):
    return [e["action"] for e in path["events"] if e["action"] is not None]


class PathExecutionTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.PathExecution", "ORProof.Expected").check_returncode()
        cls.study = (FOLDER/"execution.json").read_text()

    def test_all_action_sequences_ties_and_exit_only(self):
        # Independent composition count for a loop advancing by one or two.
        def sequences(left):
            if not left:
                yield []
            for d in (1, 2):
                if d <= left:
                    for rest in sequences(left-d):
                        yield [d]+rest

        spec = dict(SPEC, data=[dict(capacity=n) for n in (0, 2, 4, 14)])
        args = capture(BASE.replace("prefer delta", "prefer 0"), spec)
        receipt = proof.certify(*args)
        self.assertEqual((receipt["setup_steps"], receipt["steps_per_visit"]), (2, 4))
        self.assertEqual(receipt["writes_per_visit"], 2)
        for n, row in zip((0, 1, 2, 7), args[-1]):
            self.assertEqual([choices(r) for r in row["paths"]], list(sequences(n)))
            self.assertEqual(choices(row["preferred"][0]), [1]*n)
            self.assertEqual((row["fuel"], row["max_steps"]), (8, 34))
            for path in row["paths"]:
                self.assertEqual(path["answer"], n)
                self.assertEqual(row["max_writes"], 18)
                self.assertEqual(path["writes"], 2+2*len(choices(path)))
                self.assertEqual(path["visits"], len(choices(path))+1)
                self.assertEqual(len(path["events"])+2, 4*len(choices(path))+4)
        for name in ("host_allExecutions", "host_matchesBody", "host_widthBound",
                     "ORProof.PathExecution.exact_paths", "ORProof.PathExecution.included",
                     "host_matches_paths3", "host_matches_preferred3"):
            self.assertIn(name, receipt["axioms"])

    def test_signed_minimum_hits_step_bound_including_zero_iterations(self):
        spec = deepcopy(SPEC)
        spec["problem"].update(params={"goal": "Int", "top": "Int"},
                               assumptions=[["<=", -3, "goal"], ["<=", "goal", "top"], ["==", "top", 5]],
                               decisions={"levelOut": {"type": "Int", "domain": [-3, 5]}},
                               constraints=[["<=", "goal", "levelOut"]], direction="minimize", objective="levelOut")
        spec["analysis"]["computation"]["observations"] = {
            k: dict(when="start", granularity="whole", provenance="input") for k in ("goal", "top")}
        spec["data"] = [dict(goal=g, top=5) for g in (-3, 0, 5)]
        source = """program v1

algorithm Descend() implements host
  state level = top
  while goal < level invariant goal <= level invariant level <= top decreases level - goal
    update level = level - 1
  return levelOut = level
"""
        args = capture(source, spec)
        receipt = proof.certify(*args)
        self.assertEqual((receipt["setup_steps"], receipt["steps_per_visit"]), (1, 2))
        for data, row in zip(spec["data"], args[-1]):
            path, = row["paths"]
            self.assertEqual(path["answer"], data["goal"])
            self.assertEqual(row["max_steps"], 1+2*(6-data["goal"]))
            self.assertEqual(1+len(path["events"]), row["max_steps"])

    def test_fixed_selector_and_alternate_objective(self):
        spec = deepcopy(SPEC)
        spec["contract"]["actions"] = "fixed"
        spec["problem"].update(direction="minimize", objective=["-", 7, "x"])
        args = capture(PREFER_TWO, spec)
        proof.certify(*args)
        changed, task = args[:2]
        original = compile_draft(task.contract.problem, parse(BASE)[0])
        self.assertEqual(original.bind(task).selector, original.selector)
        self.assertEqual(changed.bind(task).selector, changed.selector)
        self.assertNotEqual(original.bind(task).selector, changed.bind(task).selector)
        row = args[-1][-1]
        self.assertEqual(row["preferred"], row["paths"])
        self.assertEqual(choices(row["preferred"][0]), [2])

    def test_empty_fallback_parallel_assignment_assertion_and_early_return(self):
        fallback = GUARD.replace("    if delta", "    else\n      update delta = 1\n    if delta")
        args = capture(fallback)
        proof.certify(*args)
        empty = args[-1][0]["paths"][0]
        self.assertEqual((choices(empty), empty["answer"]), ([], 1))
        self.assertEqual(empty["events"][1]["allowed"], [])
        self.assertEqual(empty["writes"], 4)
        mixed = BASE.replace("    if delta == 1", "    assert 1 <= delta\n"
                             "    if delta == 1 and capacity == 2\n      return x = 1\n    if delta == 1")
        mixed = mixed.replace("update count = count + delta", "update delta = 0, count = count + delta")
        args = capture(mixed)
        proof.certify(*args)
        self.assertEqual(args[-1][0]["paths"][0]["visits"], 1)
        writes = [e["writes"] for e in args[-1][1]["paths"][1]["events"] if e["writes"]]
        self.assertEqual(writes, [[[1, 0], [0, 2]]])
        self.assertEqual(args[-1][1]["paths"][1]["writes"], 5)

    def test_host_rejects_truncation_and_miscounted_steps(self):
        p, task, cases, _ = capture(BASE)
        r = run(p, task, cases[-1])
        r["counts"]["steps"] -= 1
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            outcome(p, 2, "x", r)
        limits = dict(LIMITS, paths=1)
        saved = _case(task, p, cases[-1], SPEC["data"][-1], limits)
        self.assertTrue(saved["frontier"])
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            observe(p, task, cases[-1:], [saved], 2, 4, 2, limits)

    def test_kernel_rejects_changed_coverage_steps_score_and_control(self):
        p, task, cases, rows = capture(BASE, dict(SPEC, data=[dict(capacity=4)]))

        def rejected(row, change=None):
            checks, source, names, _ = proof.generate(p, task, cases, [row])
            if change:
                old, new = change
                self.assertEqual(source.count(old), 1)
                source = source.replace(old, new)
            source, names = checks.attach(source, names)
            status, _, log = kernel.audited_module(kernel.ROOT, source, names)
            self.assertNotEqual(status, "accepted")
            self.assertIn("ORPROOF_INPUT" if change else "decide", log, log[-500:])

        row, = rows
        paths = row["paths"]
        rejected(dict(row, paths=paths[:1]))
        rejected(dict(row, paths=paths[::-1]))
        rejected(dict(row, paths=[*paths, paths[-1]]))
        rejected(dict(row, paths=[dict(paths[0], answer=1), paths[1]]))
        rejected(dict(row, paths=[dict(paths[0], visits=2), paths[1]]))
        rejected(dict(row, preferred=[paths[1]]))
        rejected(dict(row, max_steps=row["max_steps"]-1))
        rejected(dict(row, max_writes=row["max_writes"]-1))
        for key in ("steps", "writes"):
            fake = deepcopy(row)
            fake["paths"][0][key] -= 1
            rejected(fake)
        rejected(dict(row, fuel=row["fuel"]-1))
        for pos, field, value in [(0, "rank", 8), (1, "allowed", []), (1, "preferred", 2),
                                  (2, "taken", False), (3, "writes", [[0, 2]])]:
            fake = deepcopy(row)
            fake["paths"][0]["events"][pos][field] = value
            rejected(fake)
        rejected(row, ("Code.offer 3 3", "Code.offer 3 2"))
        rejected(row, ("Code.test 4 none", "Code.test 5 none"))

    def test_replay_preflight_and_misbound_candidate(self):
        with patch.object(cli.obligations, "review", side_effect=AssertionError("unexpected solver")):
            saved = dict(schema=cli.SCHEMA, binding={})
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                cli.review(self.study, BASE, "base", saved=saved, expected=identity(cli.SCHEMA, saved))

    def test_changed_score_reuses_family_but_recomputes_preferred_path(self):
        from tests.p7.unweighted import PIN
        result, digest = cli.review(self.study, PREFER_TWO, PIN)
        original, changed = result["study"]["revisions"]
        self.assertTrue(result["study"]["cold_checked"])
        self.assertTrue(changed["work"]["root_hit"])
        self.assertEqual(original["all_paths"], changed["all_paths"])
        self.assertIsNone(original["delivery"]["selector"])
        self.assertIsNone(changed["delivery"]["selector"])
        self.assertNotEqual(original["delivery"]["subject"], changed["delivery"]["subject"])
        self.assertNotEqual(original["delivery"]["dependencies"], changed["delivery"]["dependencies"])
        self.assertEqual(original["cases"][1]["default"]["actions"], [1, 1])
        self.assertEqual(changed["cases"][1]["default"]["actions"], [2])
        self.assertEqual(choices(result["cases"][1]["preferred"][0]), [2])
        self.assertEqual(cli.summarize(result)["preferred_steps"], [8, 8])
        self.assertEqual([choices(p) for p in result["cases"][1]["paths"]], [[1, 1], [2]])
        self.assertEqual(result["proof"]["runtime_refinement"], "open")
        self.assertEqual(digest, identity(cli.SCHEMA, result))
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            cli.review(self.study, BASE, PIN, saved=result, expected=digest)
