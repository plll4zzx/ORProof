"""Structural search from the unmodified greedy seed and hostile checkpoint replay."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from core.program import lower, replay
from frontends.analysis import inputs
from library.schedule_search import schedule_queue, schedule_space

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"
TASK, (BAD, EQUAL, EMPTY) = inputs(EX/"two_machines.json", EX/"analysis/b01.json",
                                   EX/"analysis/offline.json",
                                   [EX/"analysis"/(name+".json") for name in ("bad_order", "three_equal", "empty")])
SEED = load(EX/"program/greedy.json")
SCAN = load(EX/"synthesis/scan.patch.json")


def fill(node, body):
    return dict(op="fill", node=node, body=body)


def cli(*args, code=0):
    result = subprocess.run([sys.executable, "-B", "-m", "frontends.synthesize", *args],
                            capture_output=True, cwd=ROOT)
    if result.returncode != code:
        raise AssertionError((result.returncode, result.stderr, result.stdout[:500]))
    return json.loads(result.stdout)


class Synthesis(TestCase):
    def setUp(self):
        self.space = schedule_space(TASK, SEED)
        self.seed = self.space.seed
        self.queue = schedule_queue(self.space, (BAD, EQUAL, EMPTY), [SCAN])

    def test_seed_and_independent_revision(self):
        self.assertEqual(self.seed.source, SEED)
        self.assertEqual(self.space.inspect()["base"], SCAN["base"])
        proposal = deepcopy(SCAN)
        new = self.space.apply(self.seed, proposal)
        proposal["edits"].clear()
        self.assertEqual(len(new.patch["edits"]), 2)
        self.assertEqual(new.parent, self.seed.id)
        self.assertEqual(len(new.program.procedures[0].blocks), 23)
        self.assertEqual(len(self.seed.program.procedures[0].blocks), 12)
        with self.assertRaisesRegex(Diagnostic, "E_STALE"):
            self.space.apply(new, SCAN)
        new.parts["preprocess"] = []
        with self.assertRaises(Diagnostic):
            self.space.apply(new, dict(SCAN, base=new.id))

    def test_locked_sites_local_writes_and_types(self):
        change = SCAN["edits"][0]
        for edits, code in (
            ([fill("contract", [])], "E_PERMISSION"),
            ([fill("guard", [])], "E_PERMISSION"),
            ([change, change], "E_DUPLICATE"),
            ([fill("preprocess", [["update", [[["at", "load", 0], 1]]]])], "E_WRITE"),
            ([fill("preprocess", [["let", "leak", ["at", "plan", 0]]])], "E_PERMISSION"),
            ([fill("preprocess", [["call", "leak", "Least", [0, 1]]])], "E_PERMISSION"),
            ([fill("preprocess", [["if", ["==", "n", 0], [["return", {"m": "plan"}]], []]])],
             "E_PERMISSION"),
            ([dict(op="fill", node="preference", expression=["at", "plan", 0])], "E_PERMISSION"),
            ([fill("position", [["let", "j", True]])], "E_TYPE"),
        ):
            with self.subTest(edits=edits), self.assertRaisesRegex(Diagnostic, code):
                self.space.apply(self.seed, dict(SCAN, edits=edits))
        self.assertEqual(self.seed.source, SEED)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            self.space.apply(self.seed, dict(SCAN, task="different"))

    def test_arrival_visibility(self):
        online, _ = inputs(EX/"two_machines.json", EX/"analysis/b01.json", EX/"analysis/online.json", [])
        space = schedule_space(online, SEED)
        with self.assertRaisesRegex(Diagnostic, "E_VISIBILITY"):
            space.apply(space.seed, dict(SCAN, base=space.seed.id, task=online.id))

    def test_new_subroutine_and_score_without_proof_rule(self):
        helper = dict(name="Identity", params=[["k", "Nat"]], result="Nat", requires=[],
                      ensures=[["==", "result", "k"]], decreases=None, body=[["return", "k"]])
        proposal = dict(SCAN, edits=[fill("helpers", [helper]), fill("position", [["call", "j", "Identity", ["i"]]])])
        child = self.space.apply(self.seed, proposal)
        score = dict(SCAN, base=child.id, edits=[dict(op="fill", node="preference", expression=["-", 1, "machine"])])
        q = schedule_queue(self.space, (EQUAL,), [proposal, score])
        saved, _ = q.run(3)
        self.assertEqual(saved["records"][2]["revision"]["parent"], child.id)
        for row in saved["records"][1:]:
            self.assertEqual(row["status"], "screened")
            self.assertEqual(row["family"], "open")
            self.assertEqual(row["expansion"]["status"], "open")
        self.assertEqual(q.run(saved=saved)[0], saved)

    def test_real_counterexample_does_not_transfer_to_repaired_program(self):
        state, revs = self.queue.run(3)
        seed, agent, child = state["records"]
        self.assertEqual([x["origin"] for x in state["records"]], ["seed", "agent", "derived"])
        self.assertEqual(agent["expansion"]["target"], child["revision"]["id"])
        self.assertEqual(child["revision"]["parent"], agent["revision"]["id"])
        self.assertEqual(child["status"], "screened")
        self.assertEqual(child["family"], "open")
        self.assertEqual([x["objective"] for x in child["training"][0]["paths"]], [2, 2])
        for row in (seed, agent):
            self.assertEqual(row["status"], "refuted")
            self.assertEqual(row["witness"]["actions"], [0, 1, 0])
            self.assertEqual(row["witness"]["violation"], {"rat": [1, 3]})
            self.assertEqual([x["objective"] for x in row["training"][0]["paths"]], [3]*4)
            with self.assertRaisesRegex(Diagnostic, "E_ACTION"):
                replay(revs[child["revision"]["id"]].program, TASK, BAD, row["witness"])

    def test_explicit_parameter_edit_and_derived_target_share_one_revision(self):
        prefix, _ = self.queue.run(2)
        proposal = prefix["pending"][0]["revision"]["patch"]
        state, _ = schedule_queue(self.space, (BAD,), [SCAN, proposal]).run(10)
        self.assertEqual(state["spent"], 3)
        child = state["records"][2]
        self.assertEqual(child["origin"], "agent")
        self.assertEqual(child["revision"]["id"], child["expansion"]["target"])
        self.assertEqual(child["revision"]["id"], state["records"][1]["expansion"]["target"])

    def test_abstract_violation_cannot_reject(self):
        # The relaxation allows z = 11, but 4 + 8 = 12 on either machine.
        point = dict(branch="small", base=8, a=4, b=4, q=8, z=11)
        state, _ = schedule_queue(self.space, (EQUAL,), [SCAN], points=[point]).run(3)
        record = state["records"][1]
        self.assertEqual(record["hints"][0]["abstract_gap"], {"rat": [1, 3]})
        self.assertFalse(record["hints"][0]["counterexample"])
        self.assertIsNone(record["witness"])
        self.assertEqual(record["status"], "screened")
        self.assertEqual(state["records"][2]["hints"][0]["status"], "unmatched")

    def test_resource_gaps_are_not_refutations(self):
        for limits in (dict(fuel=1), dict(paths=1)):
            state, _ = schedule_queue(self.space, (EQUAL,), [SCAN], **limits).run(3)
            for row in state["records"]:
                self.assertEqual(row["status"], "open")
                self.assertIsNone(row["witness"])
                self.assertEqual(row["training"][0]["coverage"], "open")

    def test_prefix_resume_and_replay(self):
        zero, _ = self.queue.run()
        self.assertEqual(zero["spent"], 0)
        prefix, _ = self.queue.run(2, zero)
        self.assertEqual(prefix["status"], "paused")
        self.assertEqual(prefix["pending"][0]["origin"], "derived")
        full, _ = self.queue.run(100)
        with patch("core.analysis.linear.Branch.propose", side_effect=AssertionError("regenerated")):
            resumed, _ = self.queue.run(1, json.loads(json.dumps(prefix)))
            self.assertEqual(self.queue.run(saved=resumed)[0], full)
        self.assertEqual(resumed, full)
        self.assertEqual(full["spent"], 3)

    def test_forged_checkpoint_and_changed_host(self):
        prefix, _ = self.queue.run(2)
        for path, value in (
            (("scope", "space", "task"), "another"), (("spent",), True), (("pending",), []),
            (("records", 0, "witness", "actions"), [0, 1, 1]),
            (("records", 0, "witness", "trace"), []), (("records", 1, "status"), "proved"),
            (("records", 1, "expansion", "certificate", "candidate"), self.seed.program.id),
        ):
            saved = deepcopy(prefix)
            cursor = saved
            for key in path[:-1]:
                cursor = cursor[key]
            cursor[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(Diagnostic):
                self.queue.run(1, saved)
        for q in (schedule_queue(self.space, (BAD,), [SCAN]),
                  schedule_queue(self.space, (BAD, EQUAL, EMPTY), [SCAN], fuel=1)):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                q.run(1, prefix)

    def test_kernel_export_from_checkpoint(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/"queue.json"
            state = cli("--budget", "2", "--emit", "checkpoint")
            path.write_text(json.dumps(state), encoding="utf8")
            self.assertEqual(cli("--replay", str(path), "--emit", "checkpoint"), state)
            denied = cli("--resume", str(path), "--screen-only", "--emit", "program", code=1)
            self.assertEqual(denied["diagnostic"]["code"], "E_SCOPE")
            program = cli("--resume", str(path), "--budget", "1", "--emit", "program")
            cert = state["records"][1]["expansion"]["certificate"]
            self.assertEqual(cert["projection"]["result"]["parameter"], {"rat": [2, 3]})
            self.assertEqual(lower(TASK.contract.problem, program).id, cert["candidate"])
