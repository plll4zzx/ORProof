"""Frozen search choices, budgeted recovery, hostile archives and two directions."""
from copy import deepcopy
from fractions import Fraction
from importlib.util import find_spec
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.backends.discrete import observe_solves
from core.math import Diagnostic, load
from core.semantics import reify
from core.synthesis.branch_policy import explain
from core.synthesis.branch_search import choose, command, contact, feedback
from core.transforms.symbolic import endpoints
from frontends.branch_trial import TrialHost, register, replay, run
from frontends.mps import PILOT, read_file, registered
from tests.test_branch_bound import BASE, RAW, SOLVER, plan, symbolic

EX = PILOT.parents[1]/"agent"


def trial():
    return register(RAW, BASE, load(EX/"fork-trial.json"))


def view():
    request = plan()
    receipt = dict(request=request, proposal=BASE, tree=symbolic(request))
    allowed = explain(receipt, dict(weights=[], split=[""]), dict(attempts=7, splits=2))
    return dict(result=dict(request=request, proposal=deepcopy(BASE), target=reify(endpoints(RAW)[1])),
                obligations=allowed, remaining=dict(attempts=7, splits=2))


class Choice(TestCase):
    def test_selector_blind_to_names_incumbent_and_identity(self):
        reply = view()
        model = feedback(reply)
        reply.update(task="label", head="known result", gap=0, met=True)
        reply["result"]["proposal"].update(point=[0, 0], value=123)
        reply["result"]["target"]["scenarios"][0]["rows"][0]["rule"] = "old answer"
        reply["result"]["target"]["variables"][0]["name"] = "other"
        reply["obligations"][0]["allowed"][0]["cuts"][0]["variable"] = "other"
        self.assertEqual(model, feedback(reply))
        first = choose(model, "ordered", [])
        choice = choose(model, "fractional", [])
        self.assertEqual(first["edit"]["column"], 0)
        self.assertEqual(choice["edit"]["column"], 1)
        self.assertEqual(choice["reason"]["contact"], [dict(rat=[2, 1]), dict(rat=[1, 2])])
        self.assertEqual(choice["edit"]["cut"], 0)
        self.assertEqual(choose(dict(model, attempts=1), "fractional", [])["op"], "check")

    def test_active_rows_and_box_are_necessary_for_ranking(self):
        model = feedback(view())
        leaf = model["leaves"][0]
        self.assertEqual(contact(model, leaf), [2, Fraction(1, 2)])
        self.assertIsNone(contact(model, dict(leaf, intervals=[[0, 4], [0, 0]])))
        self.assertIsNone(contact(model, dict(leaf, weights=[0, 0])))
        # A zero-price row must still be feasible at a reconstructed point.
        rows = model["rows"]+[([1, 0], "ge", 3)]
        self.assertIsNone(contact(dict(model, rows=rows), dict(leaf, weights=leaf["weights"]+[0])))
        self.assertEqual(contact(dict(model, direction="maximize", objective=[-1, 0]), leaf),
                         [2, Fraction(1, 2)])

    def test_priority_repair_failure_and_unavailable_actions(self):
        model = feedback(view())
        leaf = model["leaves"][0]
        weak = dict(leaf, path="L", price=True, weights=[0, 0], needed=dict(kind="lower", value=7))
        model["leaves"] = [dict(leaf, path="R"), weak]
        choice = choose(model, "fractional", [])
        self.assertEqual(choice["edit"], dict(kind="weights", path="L", method="dual"))
        self.assertEqual(choice["reason"]["deficit"], 5)
        again = choose(model, "fractional", [dict(choice=choice, evidence=None)])
        self.assertEqual(again["edit"]["kind"], "split")
        self.assertEqual(again["edit"]["path"], "L")
        model["leaves"] = [dict(weak, cuts=[], price=False)]
        self.assertEqual(choose(model, "fractional", [])["reason"]["rule"], "no_candidate")

    def test_no_preselected_tree_or_changed_registration(self):
        cfg = trial()["policy"]
        split = dict(path="", variable="y1", cut=0, method="provided", left=[0, 1], right=[1, 0])
        with self.assertRaisesRegex(Diagnostic, "E_POLICY"):
            register(RAW, BASE, dict(cfg, request=plan(split)))
        with TemporaryDirectory() as directory:
            dest = Path(directory)/"run"
            for data, raw in [(dict(trial(), arms=["fractional"]), RAW), (trial(), RAW+b"\n")]:
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    run(data, raw, None, dest)
                self.assertFalse(dest.exists())


class Trials(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    @skipUnless(find_spec("z3"), "trial requires Z3")
    def test_pause_repair_cold_replay_and_goal(self):
        cfg = trial()
        path = self.root/"run"
        first = run(cfg, RAW, None, path, steps=1)
        self.assertEqual(first["comparison"]["status"], "incomplete")
        self.assertTrue(all(t["stop"] == "paused" for t in first["traces"]))
        self.assertEqual([w["calls"] for w in first["observations"]], [0, 0])
        done = run(cfg, RAW, None, path, previous=json.loads(json.dumps(first)))
        a, b = done["traces"]
        self.assertEqual(a["initial"], b["initial"])
        self.assertEqual(done["comparison"]["qualified"], ["fractional"])
        self.assertEqual(done["comparison"]["original_gain"], 6)
        self.assertEqual(b["final"]["gap"], 0)
        self.assertEqual(b["final"]["bound"], dict(kind="upper", value=13))
        self.assertEqual([r["choice"]["op"] for r in b["history"]], ["apply"]*3+["check"])
        self.assertEqual(done["observations"][1]["calls"], 2)
        for paused, after, work in zip(first["traces"], done["traces"], done["observations"]):
            self.assertEqual(paused["history"], after["history"][:1])
            self.assertEqual(work["startup"]["restored_attempts"], 1)
            self.assertGreater(work["lean_ns"], 0)
            self.assertEqual(work["missing"], 0)
            self.assertEqual(after["final"]["remaining"]["attempts"]+len(after["history"]), 7)
        with patch(SOLVER, side_effect=AssertionError), observe_solves() as calls:
            result = replay(cfg, RAW, None, json.loads(json.dumps(done)))
            self.assertEqual(result["solver_calls"], 0)
            self.assertEqual(calls, [])
            self.assertEqual(result["comparison"], done["comparison"])
            with self.assertRaisesRegex(Diagnostic, "E_STALE"):
                run(cfg, RAW, None, path, previous=first)

    def test_forged_decision_or_evidence_fails(self):
        cfg = trial()
        h = TrialHost(cfg, RAW, None, "fractional", self.root/"one")
        h.advance()
        for what in ("choice", "evidence", "bound"):
            trace = deepcopy(h.trace())
            row = trace["history"][0]
            if what == "choice":
                row["choice"]["reason"]["deficit"] += 1
            elif what == "evidence":
                row["evidence"]["weights"] = [0, 0]
            else:
                row["after"]["bound"]["value"] += 1
            with self.subTest(what=what), self.assertRaises(Diagnostic):
                TrialHost(cfg, RAW, None, "fractional", self.root/what).replay(trace)

    def test_abandoned_attempt_is_not_a_proof_or_a_refund(self):
        cfg = trial()
        path = self.root/"crash"
        host = TrialHost(cfg, RAW, None, "ordered", path)
        reply = host.inspect()
        # Simulate the gap after the reservation transaction and before the solver starts.
        host._transition(command(reply, host.next(reply)))
        restored = TrialHost(cfg, RAW, None, "ordered", path)
        row, = restored.trace()["history"]
        self.assertIsNone(row["evidence"])
        self.assertEqual(row["after"]["remaining"], dict(attempts=6, splits=1))
        self.assertEqual(restored.measurements()["missing"], 1)
        self.assertEqual(row["after"]["head"], reply["head"])
        self.assertNotEqual(restored.next(restored.inspect()), row["choice"])
        with self.assertRaises(Diagnostic):
            TrialHost(cfg, RAW, None, "fractional", path)

    @skipUnless(os.environ.get("ORPROOF_P0033") and find_spec("z3"), "registered local MIPLIB archive and Z3")
    def test_registered_minimum_with_unresolved_leaves(self):
        raw = registered(read_file(Path(os.environ["ORPROOF_P0033"])))[0]
        cfg = register(raw, load(PILOT.with_name("p0033-map.json")), load(EX/"p0033-trial.json"))
        done = run(cfg, raw, None, self.root/"min")
        self.assertEqual(done["comparison"]["status"], "checked")
        self.assertEqual(done["comparison"]["qualified"], [])
        self.assertIn(False, done["comparison"]["improved"])
        for trace in done["traces"]:
            self.assertEqual(trace["initial"]["bound"], dict(kind="lower", value=2521))
            self.assertTrue(trace["final"]["open"])
            self.assertGreater(trace["final"]["shortfall"], 0)
            self.assertTrue(all(r["improvement"] >= 0 for r in trace["history"]))
