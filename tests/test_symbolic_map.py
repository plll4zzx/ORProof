"""Algebraic transfer, adversarial kernels and an external 33-axis regression."""
from copy import deepcopy
from itertools import product
import json
import os
from pathlib import Path
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import Diagnostic, load
from core.semantics import lower_witness, reify, source_value
from core.transforms.fixed import _apply
from core.transforms.symbolic import check, endpoints
from formal import kernel
from formal.symbolic_map import certify, generate
from frontends.mps import PILOT, registered

RAW = b"""NAME demo
OBJSENSE
 MAX
ROWS
 N score
 L limit
 G repeat
COLUMNS
 mark 'MARKER' 'INTORG'
 a score 6 limit 1
 end 'MARKER' 'INTEND'
 b score 4 repeat 1
RHS
 r limit 2 score -7
BOUNDS
 LO v a -1
 UP v a 3
 BV v b
ENDATA
"""
TIGHT = dict(point=[0, 0], value=0, weights=[3, 0])
LOOSE = dict(TIGHT, weights=[0, 0])


def encode(data):
    return json.dumps(data, separators=(",", ":")).encode()


def plan(**changes):
    return encode(dict(endpoints(RAW)[2], **changes))


class AlgebraTests(TestCase):
    def test_reversal_and_bound_units(self):
        a, b, p, trace, _ = endpoints(RAW)
        self.assertEqual((p["scale"], p["offset"]), (2, -23))
        self.assertEqual(len(trace), 2)
        self.assertEqual(reify(b)["objective"], [2, 3])
        for x in product(range(-1, 4), range(2)):
            y = _apply(p["encode"], x)
            self.assertEqual(y, [1-x[1], 2-x[0]])
            self.assertEqual(_apply(p["decode"], y), list(x))
            failed, v = source_value(reify(a), x)
            other, u = source_value(reify(b), y)
            self.assertEqual(bool(failed), bool(other))
            self.assertEqual(-v, 2*u-23)
        r = check(a, b, p, LOOSE)
        self.assertEqual(r["target_bound"], dict(kind="lower", value=-3))
        self.assertEqual(r["original_bound"], dict(kind="upper", value=29))
        self.assertEqual(r["absolute_gap"], 6)
        self.assertEqual(check(a, b, p, TIGHT)["status"], "optimal")

    def test_stop_wrong_constant_inverse_and_target(self):
        _, b, p, _, _ = endpoints(RAW)
        axes = deepcopy(p["encode"])
        axes[1]["offset"] += 1
        variables = deepcopy(p["variables"])
        variables[1]["hi"] = 1
        for recipe in [plan(scale=3), plan(scale=0), plan(offset=-16), plan(encode=axes),
                       plan(variables=variables), plan(dropped=[["base", "bogus"]])]:
            with self.assertRaises(Diagnostic):
                endpoints(RAW, recipe)
        q = reify(b)
        for key, value in (("direction", "maximize"), ("constant", 7), ("objective", [3, 2])):
            with self.assertRaisesRegex(Diagnostic, "/target"):
                endpoints(RAW, candidate=encode(dict(q, **{key: value})))

    def test_reject_illegal_proposals(self):
        a, b, p, _, _ = endpoints(RAW)
        for proposal in [dict(TIGHT, point=[0, -1], value=-3), dict(TIGHT, value=23),
                         dict(weights=[False, 0]), dict(weights=[-1, 1]),
                         dict(weights=[1]), dict(weights=[dict(rat=[1, 0]), 0])]:
            with self.assertRaises(Diagnostic):
                check(a, b, p, proposal)
        for goal, proposal in [("optimal", LOOSE), ("recover", dict(weights=[0, 0]))]:
            with self.assertRaises(Diagnostic):
                certify(RAW, proposal=proposal, goal=goal)


class TransferTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exact = certify(RAW, proposal=TIGHT, goal="optimal")

    def test_close_and_replay(self):
        self.assertIn("originalOptimum", self.exact["axioms"])
        self.assertEqual(self.exact["result"]["recovered"], dict(point=[2, 1], value=23))
        with patch("core.transforms.symbolic.backends.solve", side_effect=AssertionError):
            self.assertEqual(certify(RAW, replay=self.exact, goal="optimal"), self.exact)
            modified = deepcopy(self.exact)
            modified["result"]["original_bound"]["kind"] = "lower"
            with self.assertRaisesRegex(Diagnostic, "/replay"):
                certify(RAW, replay=modified, goal="optimal")

    def test_relaxation_never_implies_recovery(self):
        for rule, point, weights in [("limit", [0, -1], [0]), ("repeat", [0, 0], [3])]:
            recipe = plan(dropped=[["base", rule]])
            witness = dict(point=point, value=3*point[1], weights=weights)
            report = certify(RAW, recipe, proposal=witness)
            self.assertEqual(report["result"]["status"], "bound_only")
            self.assertNotIn("recoveryRule", report["axioms"])
            self.assertEqual(bool(report["result"]["withheld"]["violations"]), rule == "limit")
            with self.assertRaisesRegex(Diagnostic, "E_TRANSFER"):
                certify(RAW, recipe, proposal=witness, goal="recover")

    def test_bound_without_point(self):
        report = certify(RAW, proposal=dict(weights=[dict(rat=[11, 4]), 0]))
        self.assertEqual(report["result"]["original_bound"], dict(kind="upper", value=23))
        self.assertEqual(report["result"]["certificate"]["residual"], -1)
        self.assertIsNone(report["result"]["recovered"])
        self.assertNotIn("targetPoint", report["axioms"])
        self.assertNotIn("originalOptimum", report["axioms"])
        self.assertIn("originalDirection", report["axioms"])

    def test_forgery_bypassing_python(self):
        a, b, p, _, recipe = endpoints(RAW)
        result = check(a, b, p, TIGHT)

        def reject(candidate=b, mapping=recipe, altered=result):
            source, names = generate(RAW, a, candidate, mapping, TIGHT, altered)
            status, _, log = kernel.check_module(kernel.ROOT, source, names)
            self.assertNotEqual(status, "accepted")
            self.assertTrue(any(s in log for s in ("decide", "type mismatch")), log[-500:])
            return log

        reject(mapping=plan(offset=-16))
        reject(mapping=plan(dropped=[["base", "repeat"]]))
        reject(candidate=lower_witness(encode(dict(reify(b), direction="maximize"))))
        reject(altered=dict(result, original_bound=dict(kind="lower", value=23)))
        reject(altered=dict(result, certificate=dict(result["certificate"], normalized=1)))
        reverse = deepcopy(p["decode"])
        reverse[0]["offset"] -= 1
        reject(mapping=plan(decode=reverse))
        # Remove even a redundant rule, with a matching target, and attempt recovery.
        relaxed = plan(dropped=[["base", "repeat"]])
        _, weakened, _, _, _ = endpoints(RAW, relaxed)
        self.assertIn("plan.dropped = []", reject(weakened, relaxed))

    @skipUnless(os.environ.get("ORPROOF_P0033"), "provide the pinned MIPLIB compressed input")
    def test_external_algebraic_bound(self):
        raw, _ = registered(Path(os.environ["ORPROOF_P0033"]).read_bytes())
        proposal = load(PILOT.with_name("p0033-map.json"))
        with patch("core.semantics.points", side_effect=AssertionError), \
             patch("core.transforms.fixed.points", side_effect=AssertionError), \
             patch("core.transforms.symbolic.backends.solve", side_effect=AssertionError):
            r = certify(raw, proposal=proposal, goal="recover")
        self.assertIn("originalDirection", r["axioms"])
        self.assertIn("originalGap", r["axioms"])
        self.assertNotIn("originalOptimum", r["axioms"])
        self.assertEqual(r["result"]["target_bound"], dict(kind="upper", value=4755))
        self.assertEqual(r["result"]["original_bound"], dict(kind="lower", value=2521))
        self.assertEqual(r["result"]["recovered"]["value"], 3089)
        self.assertEqual(r["result"]["absolute_gap"], 568)
        with self.assertRaisesRegex(Diagnostic, "E_GAP"):
            certify(raw, proposal=proposal, goal="optimal")
