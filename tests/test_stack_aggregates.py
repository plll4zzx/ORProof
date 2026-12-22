"""Typed stack aggregates, including empty domains and actual execution accounts."""
import json
from unittest import TestCase

from core.math import load
from core.program import explore, lower, run
from formal import kernel, stack_machine as machine, stack_paths as paths
from frontends.program_text import parse
from frontends.task import compile_task
from tests.p7.unweighted import ROOT
from tests.test_move_first import compile_program, P, HOST, EX


def signed(rates, term):
    c = compile_task(ROOT, load(ROOT/"examples/p7/tariff/scan-task.json"))
    data = dict(n=len(rates), rate=rates)
    case = c.instance.problem.bind(data)
    source = f"""program v1

algorithm Read() implements host
  let total = {term}
  if total < 0
    return x = 1
  return x = 0
"""
    program = lower(case.problem, parse(source)[0])
    enc = machine.Encode.from_program(program, case)
    return enc, json.dumps(data), run(program, c.analysis, case)


def tree(jobs):
    data = dict(n=len(jobs), p=jobs)
    instance = P.bind(data)
    program = compile_program()
    enc = paths.Encode.from_program(program, instance)
    runs = explore(program, HOST, instance)["executions"]
    bundle = enc.bundle(runs, runs.index(run(program, HOST, instance)))
    contract = (EX/"analysis/b01.json").read_text(encoding="utf8")
    return enc.model(), enc.keys(), json.dumps(data), contract, True, bundle, [r["answer"] for r in bundle["paths"]]


class StackAggregates(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.StackPaths", "ORProof.Expected").check_returncode()

    def check_module(self, generated, rejection=None):
        source, names = generated
        status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
        if rejection is not None:
            self.assertNotEqual(status, "accepted")
            self.assertIn(rejection, log)
        else:
            self.assertEqual(status, "accepted", log[-1200:])
            self.assertEqual(set(axioms), set(names))

    def test_empty_default_first_item_nested_binders_and_ceilings(self):
        for rates, term, answer, comparisons in [
            ([], "maximum(i, n, rate[i], 0 - 7)", 1, 1),
            ([-5,-3], "maximum(i, n, rate[i], 0)", 1, 2),
            ([-3], "maximum(i, n, rate[i], ceil_div(n, 0))", 1, 1),
            ([1]*3, "ceil_div(n, 2) - 2", 0, 1),
            ([-2,-3], "sum(k, n, maximum(i, n, rate[i] + rate[k], 0))", 1, 3),
        ]:
            with self.subTest(term=term):
                enc, raw, result = signed(rates, term)
                report = enc.report(result)
                self.assertEqual(report["answer"], [[answer]])
                self.assertEqual(report["account"]["total"]["comparisons"], comparisons)
                self.check_module(machine.generate(enc.model(), enc.keys(), raw, report, [[answer]]))

    def test_wrong_default_omitted_comparison_and_zero_divisor(self):
        enc, raw, result = signed([], "maximum(i, n, rate[i], 0 - 7)")
        bad, _, _ = signed([], "maximum(i, n, rate[i], 0)")
        self.check_module(machine.generate(bad.model(), bad.keys(), raw, enc.report(result), [[1]]),
                          "ORPROOF_STACK_REJECTED")
        enc, raw, result = signed([-5,-3], "maximum(i, n, rate[i], 0)")
        report = enc.report(result)
        report["account"]["total"]["comparisons"] -= 1
        report["account"]["phases"][3]["comparisons"] -= 1
        self.check_module(machine.generate(enc.model(), enc.keys(), raw, report, [[1]]),
                          "ORPROOF_STACK_REJECTED")
        good, raw, result = signed([], "ceil_div(1, 1)")
        zero, _, failure = signed([], "ceil_div(1, 0)")
        self.assertEqual(failure["diagnostic"]["code"], "E_ZERO")
        self.check_module(machine.generate(zero.model(), zero.keys(), raw, good.report(result), [[0]]),
                          "ORPROOF_STACK_REJECTED")

    def test_changed_divisor_cannot_be_hidden_behind_equal_results(self):
        enc, raw, result = signed([1], "ceil_div(n, 2) - 1")
        other, _, same = signed([1], "ceil_div(n, 3) - 1")
        self.assertEqual(enc.report(result), other.report(same))
        self.check_module(machine.generate(other.model(), enc.keys(), raw, enc.report(result), [[0]]),
                          "translation")

    def test_original_move_first_including_ties_and_threshold_equality(self):
        for jobs, count in [([],1), ([0]*3,8), ([1,1,2],2), ([4,5,2,2],2), ([2**100],2), ([2]*3,4)]:
            with self.subTest(jobs=jobs):
                args = tree(jobs)
                self.assertEqual(len(args[-1]), count)
                self.check_module(paths.generate(*args))

    def test_same_selected_path_does_not_authorize_missing_tie(self):
        args = tree([0,0])
        self.assertEqual(args[5]["selected"], 0)
        args[5]["paths"].pop()
        args[6].pop()
        self.check_module(paths.generate(*args), "ORPROOF_PATHS_REJECTED")
