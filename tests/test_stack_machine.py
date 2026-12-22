"""Independent control-flow, state restoration and accounting checks for deterministic runs."""
from copy import deepcopy
from dataclasses import replace
import json
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

from core.agent_worker import bind
from core.math import Diagnostic, identity
from core.program import lower, run
from formal import kernel, stack_machine as stack
from frontends import stack_machine as cli
from frontends.program_text import parse
from frontends.task import compile_task
from tests.test_local_proofs import ROOT, example
from tests.test_obligations import SPEC

PAIR = """program v1

procedure Pairs(i: Nat) -> Nat
  requires i <= capacity
  ensures 0 <= result
  decreases capacity - i
  if i == capacity
    return 0
  call k = Single(i + 1)
  return k

procedure Single(i: Nat) -> Nat
  requires i <= capacity
  ensures 0 <= result
  decreases capacity - i
  if i == capacity
    return 0
  call k = Pairs(i + 1)
  return k + 1

algorithm Count() implements host
  state count = 0
  state used = 0
  while count < 7 and 2 * (count + 1) <= capacity invariant used == 2 * count decreases 7 - count
    call left = Pairs(used)
    assert 1 <= left
    state col = 0
    while col < 2 invariant col <= 2 decreases 2 - col
      update col = col + 1, used = used + 1
    update count = count + 1
  return x = count
"""


def pairs(capacity=5):
    task, (case,) = bind(dict(SPEC, data=[dict(capacity=capacity)]))
    program = lower(task.contract.problem, parse(PAIR)[0])
    obj = SimpleNamespace(revision=SimpleNamespace(program=program), instance=case)
    e = run(program, task, case)
    return stack.Encode(obj), json.dumps(dict(capacity=capacity)), e


def direct(name):
    manifest = example(name)
    c = compile_task(ROOT, manifest)
    data = (ROOT/manifest["imports"]["instance"]["path"]).read_text()
    return c, data, run(c.revision.program, c.analysis, c.instance)


class StackTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.StackDecode", "ORProof.Expected").check_returncode()

    def audit(self, args, accept=True, error=None):
        code, names = stack.generate(*args)
        status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
        if accept:
            self.assertEqual(status, "accepted", log[-500:])
            self.assertIn("host_onlyRun", axioms)
        else:
            self.assertNotEqual(status, "accepted")
            self.assertIn(error or "ORPROOF_STACK_REJECTED", log, log[:400])

    def test_mutual_recursion_inside_nested_iterations(self):
        for capacity in (0, 4, 5):
            m, data, e = pairs(capacity)
            self.assertEqual(e["status"], "execution_checked")
            self.assertEqual(e["output"]["point"], {"x": capacity//2})
            self.assertEqual(e["cost"]["peak_frames"], capacity+2 if capacity else 1)
            self.assertEqual([x["iterations"] for x in e["cost"]["loop_iterations"]],
                             [capacity//2, 2*(capacity//2)] if capacity else [])
            self.audit((m.model(), m.keys(), data, m.report(e), [[capacity//2]]))

    def test_recursive_and_table_programs_use_distinct_evidence_for_the_same_point(self):
        ids = set()
        for name, steps, frames, calls in [("pack", 286, 6, 72), ("pack-table", 370, 1, 1)]:
            c, data, e = direct(name)
            self.assertEqual(e["output"]["point"], {"x": [1, 1, 0, 1, 0]})
            receipt = stack.certify(c, data, e, e["output"]["point"])
            self.assertEqual(receipt["family"], "open")
            self.assertEqual(receipt["complexity"], "open")
            self.assertEqual((e["counts"]["steps"], e["cost"]["peak_frames"],
                              sum(e["cost"]["calls"].values())), (steps, frames, calls))
            for decl in ("translation", "answerBound", "completeRun", "onlyRun"):
                self.assertIn("host_"+decl, receipt["axioms"])
            ids.add(receipt["module"])
        self.assertEqual(len(ids), 2)

    def test_kernel_checks_every_control_event_and_account_even_with_the_same_answer(self):
        m, data, e = pairs(4)
        r = m.report(e)

        def reject(change):
            fake = deepcopy(r)
            change(fake)
            self.audit((m.model(), m.keys(), data, fake, [[2]]), False)

        reject(lambda x: x["events"].pop())
        reject(lambda x: x["events"].append(x["events"][-1]))
        for field, value in [("depth", 2), ("proc", 1), ("pc", 1)]:
            reject(lambda x: x["events"][0].update({field: value}))
        for key, bad in [("result", 99), ("rank", 0), ("taken", False), ("writes", [[0, [None, 77]]]),
                         ("observations", [])]:
            def mutate(x):
                event = next(ev for ev in x["events"] if ev[key] not in (None, [], bad))
                event[key] = bad
            with self.subTest(key=key):
                reject(mutate)
        reject(lambda x: x["account"]["calls"].__setitem__(1, 0))
        reject(lambda x: x["account"].update(peakFrames=1))
        reject(lambda x: x["account"]["loops"][0].__setitem__(1, 1))
        reject(lambda x: x["account"]["total"].update(reads=0))
        reject(lambda x: x["account"]["phases"].reverse())

    def test_recomputed_model_must_agree_with_typed_ir_and_raw_instance(self):
        m, data, e = pairs(4)
        report = m.report(e)
        self.audit((m.model(), m.keys(), '{"capacity":5}', report, [[2]]), False, "rfl")
        keys = json.loads(json.dumps(m.keys()))
        keys["procedures"][1][7][0][3] = 1
        self.audit((m.model(), keys, data, report, [[2]]), False, "rfl")
        self.audit((m.model(), m.keys(), data, report, [[1]]), False)

    def test_callee_rank_postcondition_and_caller_continuation_are_enforced(self):
        for change in [("decreases capacity - i", "decreases 1"),
                       ("ensures 0 <= result", "ensures 0 < result"),
                       ("decreases 2 - col", "decreases 2"),
                       ("return k + 1", "return k")]:
            m, data, e = pairs(4)
            task, _ = bind(SPEC)
            replacement = lower(task.contract.problem, parse(PAIR.replace(*change))[0])
            obj = SimpleNamespace(revision=SimpleNamespace(program=replacement),
                                  instance=SimpleNamespace(parameters=tuple(m.inputs.items())))
            bad = stack.Encode(obj)
            self.audit((bad.model(), bad.keys(), data, m.report(e), [[2]]), False)
        m, data, e = pairs(4)
        blocks = list(m.procs[0].blocks)
        at = next(i for i,b in enumerate(blocks) if b.op == "call")
        blocks[at] = replace(blocks[at], next=blocks[at].next+1)
        m.procs = (replace(m.procs[0], blocks=tuple(blocks)), *m.procs[1:])
        self.audit((m.model(), m.keys(), data, m.report(e), [[2]]), False)

    def test_indexed_site_and_peak_are_bound_even_if_totals_match(self):
        c, data, e = direct("pack-scan")
        m = stack.Encode(c)
        for k in ("sites", "peakCells"):
            report = m.report(e)
            if k == "sites":
                report["account"]["sites"][0][0][1][1] = 0
            else:
                report["account"]["peakCells"] -= 1
            self.audit((m.model(), m.keys(), data, report, report["answer"]), False)

    def test_replay_checks_input_before_solver_and_rejects_unsupported_choices(self):
        raw = (ROOT/"examples/tasks/pack.json").read_text()
        saved = dict(schema=cli.SCHEMA, binding={})
        with patch.object(cli.changes, "Study", side_effect=AssertionError("unexpected solver")):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                cli.review(raw, None, "test", saved=saved, expected=identity(cli.SCHEMA, saved))
        with self.assertRaisesRegex(Diagnostic, "E_ENCODING"):
            stack.Encode(compile_task(ROOT, example("pick-all"))).model()

    def test_verified_run_keeps_refuted_optimality_and_cold_replay(self):
        from tests.p7.unweighted import PIN
        raw = (ROOT/"examples/tasks/pack-scan.json").read_text()
        saved, digest = cli.review(raw, None, PIN)
        row, = saved["revisions"]
        self.assertEqual(row["review"]["verdict"], "refuted")
        self.assertEqual(row["execution_proof"]["scope"], "unique_typed_instance_execution")
        self.assertEqual(row["execution_proof"]["runtime_refinement"], "open")
        self.assertEqual((saved["acceptance"], saved["publication"]), ("open", "withheld"))
        self.assertEqual(digest, identity(cli.SCHEMA, saved))
        row["review"]["verdict"] = "proved"
        with self.assertRaisesRegex(Diagnostic, "identical cold reconstruction"):
            cli.review(raw, None, PIN, saved=saved, expected=identity(cli.SCHEMA, saved))
