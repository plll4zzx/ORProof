"""Check action completeness on real typed programs, independently corrupting Lean inputs."""
from copy import deepcopy
from itertools import product
import json
from types import SimpleNamespace
from unittest import TestCase

from core.agent_worker import bind
from core.math import Diagnostic
from core.program import explore, lower, run
from formal import kernel, stack_paths as paths
from frontends import stack_machine as cli
from frontends.program_text import parse
from tests.test_obligations import SPEC
from tests.test_stack_machine import ROOT, direct, example

JUMPS = """program v1

procedure Count(i: Nat) -> Nat
  requires i <= capacity
  ensures 0 <= result
  decreases capacity - i
  if capacity < i + 2
    return 0
  state jump = 0
  choose jump in range(3) where 1 <= jump and i + 2 * jump <= capacity prefer 0
  call rest = Count(i + 2 * jump)
  return rest + 1

algorithm Increments() implements host
  call count = Count(0)
  return x = count
"""


def recursive(source=JUMPS, capacity=6):
    task, (case,) = bind(dict(SPEC, data=[dict(capacity=capacity)]))
    program = lower(task.contract.problem, parse(source)[0])
    obj = SimpleNamespace(revision=SimpleNamespace(program=program), instance=case)
    enc = paths.Encode(obj)
    leaves = explore(program, task, case)["executions"]
    return enc, json.dumps(dict(capacity=capacity)), leaves, run(program, task, case)


def sample(name):
    c, raw, selected = direct(name)
    runs = explore(c.revision.program, c.analysis, c.instance)["executions"]
    contract = (ROOT/example(name)["imports"]["contract"]["path"]).read_text(encoding="utf8")
    enc = paths.Encode(c)
    bundle = enc.bundle(runs, runs.index(selected))
    return enc, raw, contract, c.analysis.contract.actions == "all", bundle


def args(enc, raw, contract, all_actions, tree):
    return [enc.model(), enc.keys(), raw, contract, all_actions, tree,
            [row["answer"] for row in tree["paths"]]]


def picks(path):
    return [m["pick"] for m in path["events"] if m["pick"]]


class StackPaths(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.StackPaths", "ORProof.Expected").check_returncode()

    def check_tree(self, params, expected=None):
        text, names = paths.generate(*params)
        status, axioms, log = kernel.audited_module(kernel.ROOT, text, names)
        if expected:
            self.assertNotEqual(status, "accepted")
            self.assertIn(expected, log, log[:300])
        else:
            self.assertEqual(status, "accepted", log[-400:])
            self.assertIn("host_completeTree", axioms)
            self.assertIn("ORProof.StackPaths.coverage", axioms)

    def reject(self, params):
        self.check_tree(params, "ORPROOF_PATHS_REJECTED")

    def test_recursive_early_returns_first_tie_and_attained_longest_path(self):
        enc, raw, runs, default = recursive()
        self.assertEqual([e["actions"] for e in runs], [[1,1,1],[1,2],[2,1]])
        self.assertEqual([e["output"]["point"]["x"] for e in runs], [3,2,2])
        self.assertEqual(default, runs[0])
        self.assertEqual([e["cost"]["peak_frames"] for e in runs], [5,4,4])
        b = enc.bundle(runs, 0)
        self.assertEqual([len(r["events"]) for r in b["paths"]], [19,14,14])
        params = args(enc, raw, '{"actions":"all"}', True, b)
        self.check_tree(params)
        for bound in (18,20):
            bad = deepcopy(params)
            bad[5]["maxSteps"] = bound
            self.reject(bad)
        bad = deepcopy(params)
        bad[5]["paths"][1]["account"]["total"]["comparisons"] -= 1
        self.reject(bad)
        bad = deepcopy(params)
        bad[5]["selected"] = 1
        self.reject(bad)

    def test_unselected_stuck_edge_cannot_be_filtered_out(self):
        bad = JUMPS.replace("  call rest", "  assert jump == 1\n  call rest")
        enc, raw, runs, selected = recursive(bad, 4)
        self.assertEqual([r["status"] for r in runs], ["execution_checked","execution_error"])
        self.assertEqual(selected, runs[0])
        self.reject(args(enc, raw, '{"actions":"all"}', True, enc.bundle([selected], 0)))

    def test_contract_bound_before_any_subset_or_decision_can_be_certified(self):
        params = args(*sample("pick-all"))
        self.check_tree(params)
        self.assertEqual(params[5]["selected"], 1)
        subset = deepcopy(params)
        subset[5]["paths"].pop(0)
        subset[5]["selected"] = 0
        subset[6].pop(0)
        self.reject(subset)
        picks(subset[5]["paths"][0])[0]["allowed"] = [1]
        self.reject(subset)
        fixed = args(*sample("pick-fixed"))
        self.check_tree(fixed)
        fixed[3] = params[3]
        self.check_tree(fixed, "rfl")
        params[6][0] = params[6][1]
        self.reject(params)

    def test_nested_fallback_restores_caller_and_counts_all_writes(self):
        params = args(*sample("schedule-batches"))
        paths = params[5]["paths"]
        self.assertEqual([p["answer"][0] for p in paths], [[0,1,0],[0,1,1],[1,0,0],[1,0,1]])
        for p in paths:
            self.assertEqual([m["fallback"] for m in picks(p)], [False,False,True,False])
            self.assertEqual(p["account"]["calls"], [1,1])
            self.assertEqual([n for _,n in p["account"]["loops"]], [2,3])
            self.assertEqual(p["account"]["total"]["indexed"], 6)
        self.check_tree(params)
        for key, value in (("fallback", False), ("action", 0), ("allowed", [0])):
            bad = deepcopy(params)
            picks(bad[5]["paths"][2])[2][key] = value
            self.reject(bad)
        bad = deepcopy(params)
        bad[5]["paths"][2] = bad[5]["paths"][1]
        bad[6][2] = bad[6][1]
        self.reject(bad)

    def test_all_small_load_sequences_against_independent_schedule_enumeration(self):
        c, _, _ = direct("schedule-batches")
        program = c.revision.program
        for n in range(5):
            for jobs in product(range(3), repeat=n):
                instance = c.instance.problem.bind(dict(n=n, p=list(jobs)))
                expected = []
                for plan in product(range(2), repeat=n):
                    loads, full = [0,0], 0
                    for job, machine in zip(jobs, plan):
                        if loads[machine] != min(loads):
                            break
                        full += int(min(loads) > 0)
                        loads[machine] += job
                    else:
                        batches = (n+1)//2
                        expected.append((list(plan), 6+3*batches+3*n+4*full, 4+5*n+batches+full))
                tree = explore(program, c.analysis, instance)
                self.assertEqual(tree["coverage"], "complete")
                actual = [(r["output"]["point"]["m"], r["counts"]["steps"], r["counts"]["writes"])
                          for r in tree["executions"]]
                self.assertEqual(actual, expected, jobs)
                self.assertEqual(run(program, c.analysis, instance)["actions"], expected[0][0])

    def test_action_projection_and_limits(self):
        enc, _, runs, default = recursive()
        bad = deepcopy(default)
        bad["actions"].pop()
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            enc.bundle([bad], 0)
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            enc.bundle([default]*(paths.MAX_PATHS+1), 0)
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            enc.bundle([default]*paths.MAX_PATHS, 0)

    def test_all_actions_refute_even_when_default_is_optimal(self):
        from tests.p7.unweighted import PIN
        raw = (ROOT/"examples/tasks/pick-all.json").read_text(encoding="utf8")
        report, _ = cli.review(raw, None, PIN)
        row, = cli.summarize(report)["revisions"]
        self.assertEqual((row["exit"], row["selected_exit"]), ("refuted", "proved"))
        self.assertEqual((row["paths"], row["selected"], row["max_steps"]), (2,1,7))
        self.assertEqual(report["revisions"][0]["execution_proof"]["family"], "open")
