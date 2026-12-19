"""Check transfers on revised source programs, including their original block identities."""
from copy import deepcopy
from dataclasses import replace
import json
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import explore, lower
from frontends.derive import materialize, verify
from library.concretize import concretize
from library.performance import analysis_model
from library.performance import verify as verify_tightness
from library.schedule_search import schedule_space, schedule_queue
from library.threshold import derive
from tests.test_synthesis import TASK, EX, SEED, SCAN, BAD, EQUAL, EMPTY


def rename(x):
    if type(x) is list:
        return [rename(y) for y in x]
    if type(x) is dict:
        return {k: rename(y) for k, y in x.items()}
    return {"j": "job_index", "i": "cursor", "load": "loads", "machine": "unit"}.get(x, x)


def variant():
    raw = rename(SEED)
    raw["procedures"][0]["body"].insert(0, ["let", "noop", ["+", "a", "b"]])
    raw["body"].insert(0, ["let", "unused", 0])
    raw["body"][6][4].insert(1, ["let", "other", ["+", "cursor", 1]])
    return raw


def revised(space):
    patch = dict(rename(SCAN), base=space.seed.id)
    scan, order = patch["edits"]
    scan["body"].insert(0, ["let", "zero", 0])
    scan["body"][-1][1] = ["<=", ["+", "k", 1], "n"]
    helper = dict(name="Shift", params=[["v", "Nat"]], result="Int", requires=[],
                  ensures=[["==", "result", ["-", "v", 0]]], decreases=None,
                  body=[["return", ["-", "v", 0]]])
    order["body"][0][2] = "start"
    order["body"].insert(0, ["call", "start", "Shift", ["cursor"]])
    patch["edits"].append(dict(op="fill", node="helpers", body=[helper]))
    return patch


class ScheduleRewrites(TestCase):
    def test_original_locations_and_lean_recheck(self):
        space = schedule_space(TASK, variant())
        self.assertEqual(space.seed.source, variant())
        self.assertEqual(space.slots["position"].output, "job_index")
        proposal = revised(space)
        queue = schedule_queue(space, (BAD, EQUAL, EMPTY), [proposal])
        state, revisions = queue.run(3)
        self.assertEqual([r["status"] for r in state["records"]], ["refuted", "refuted", "screened"])
        self.assertEqual(queue.run(saved=state)[0], state)
        record = state["records"][1]
        old = revisions[record["revision"]["id"]]
        new = revisions[record["expansion"]["target"]]
        self.assertEqual(materialize(old.source, TASK, new.program), new.source)
        self.assertEqual(lower(TASK.contract.problem, new.source).id, new.program.id)
        cert = record["expansion"]["certificate"]
        original = old.program.procedures[0].blocks
        self.assertEqual([(x.next, x.alternate) for x in original],
                         [(x.next, x.alternate) for x in new.program.procedures[0].blocks])
        location = cert["projection"]["input"]["scope"]["block"]
        self.assertNotEqual(location, 10)
        self.assertEqual(original[location].path, "/body/10/4/0")
        point = load(EX/"analysis/suspect.json")
        witness = concretize(old.program, TASK, point, instance=BAD)
        self.assertTrue(witness["counterexample"])
        proof = verify(old.program, TASK, cert)
        self.assertEqual(proof["status"], "kernel_derivation_checked")
        self.assertEqual(proof["candidate"], new.program.id)
        graph = proof["program_proof"]["kernel"]["graph"]
        self.assertEqual(graph["scope"]["program"], new.program.id)
        self.assertEqual(graph["scope"]["flow"]["roles"]["compare"], location)
        self.assertEqual(graph["scope"]["helper_flow"]["roles"]["test"], 1)
        self.assertEqual({s["rule"] for s in graph["scope"]["flow"]["reductions"]},
                         {"unused_scalar", "inline_scalar"})
        assignments = next(node for node in graph["nodes"] if node["name"] == "ledgerOK")
        self.assertEqual(assignments["path"], original[graph["scope"]["flow"]["roles"]["place"]].path)
        tight = verify_tightness(new.program, TASK, EQUAL)
        self.assertEqual(tight["status"], "kernel_tight_checked")
        self.assertEqual(tight["upper_proof"]["graph"]["scope"]["program"], new.program.id)
        self.assertEqual(tight["program_upper"], tight["class_lower"])

    def test_renaming_protected_state_does_not_grant_access(self):
        raw = json.loads(json.dumps(SEED).replace('"plan"', '"first"'))
        space = schedule_space(TASK, raw)
        edit = dict(op="fill", node="position", body=[["let", "j", ["at", "first", 0]]])
        with self.assertRaisesRegex(Diagnostic, "E_PERMISSION"):
            space.apply(space.seed, dict(SCAN, base=space.seed.id, edits=[edit]))

    def test_helper_with_different_value_needs_a_new_order_proof(self):
        space = schedule_space(TASK, variant())
        patch = revised(space)
        helper = patch["edits"][-1]["body"][0]
        helper["body"] = [["return", ["+", ["-", "v", 0], 1]]]
        helper["ensures"] = []
        result = verify(space.apply(space.seed, patch).program, TASK)
        self.assertEqual(result["program_theorem"], "open")
        self.assertIn("orderOK", result["program_proof"]["kernel"]["diagnostic_goals"])

    def test_no_cost_or_certificate_reuse(self):
        space = schedule_space(TASK, SEED)
        old = space.apply(space.seed, SCAN)
        _, saved = derive(old.program, TASK)
        raw = deepcopy(old.source)
        raw["body"].insert(5, ["let", "unused", 0])
        changed = lower(TASK.contract.problem, raw)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            derive(changed, TASK, saved)
        result, cert = derive(changed, TASK)
        self.assertNotEqual(cert["candidate"], saved["candidate"])
        self.assertEqual(cert["projection"]["result"]["parameter"], {"rat": [2, 3]})
        for data in (BAD, EMPTY, EQUAL):
            a, b = (explore(p, TASK, data)["executions"] for p in (old.program, changed))
            self.assertEqual([(v["actions"], v["output"]) for v in a], [(v["actions"], v["output"]) for v in b])
            self.assertEqual(b[0]["counts"]["steps"]-a[0]["counts"]["steps"], int(data is not EMPTY))

    def test_do_not_erase_errors_or_changed_control_flow(self):
        space = schedule_space(TASK, SEED)
        old = space.apply(space.seed, SCAN)
        for stmt in (["let", "unused", ["at", "p", "n"]], ["let", "unused", ["ceil_div", 1, 0]],
                     ["state", "unused", 0], ["assert", False]):
            raw = deepcopy(old.source)
            raw["body"].insert(5, stmt)
            with self.subTest(stmt=stmt), self.assertRaises(Diagnostic):
                analysis_model(lower(TASK.contract.problem, raw), TASK)
        main, helper = old.program.procedures
        blocks = list(main.blocks)
        blocks[10] = replace(blocks[10], alternate=blocks[10].next)
        corrupt = replace(old.program, procedures=(replace(main, blocks=tuple(blocks)), helper))
        with self.assertRaises(Diagnostic):
            analysis_model(corrupt, TASK)

    def test_do_not_assume_procedure_contracts(self):
        space = schedule_space(TASK, variant())
        for field, body in (("ensures", [["==", "result", 0]]), ("requires", [["<", "v", 1]]),
                            ("body", [["return", ["at", "p", "n"]]])):
            proposal = revised(space)
            proposal["edits"][-1]["body"][0][field] = body
            program = space.apply(space.seed, proposal).program
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                derive(program, TASK)
