"""Check the same finite instance optimum against original keys and vector slots."""
import json
from unittest import TestCase
from unittest.mock import patch

from checks.keyed import OPTIMUM, RATIONAL_OPTIMUM, verify
from core.math import Diagnostic, identity
from formal import kernel, keyed
from tests.test_keyed import guarded, inputs, receipt


def check(pair, **kwargs):
    r = receipt(*pair)
    return verify(*pair, r, r["receipt"], optimum=True, **kwargs)


class KeyedOptimum(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.KeyedOptimal", "ORProof.KeyedTypes").check_returncode()

    def test_optimal_maximum_and_replay_scope(self):
        pair = inputs("selection")
        report = check(pair)
        answer = dict(status="optimal", point=[0,0,1], numerator=6, denominator=1)
        self.assertEqual(report["schema"], OPTIMUM)
        self.assertEqual(report["comparison"]["answer"], answer)
        proof = report["proof"]
        self.assertEqual(proof["answer"], answer)
        self.assertEqual(proof["execution"], "open")
        self.assertEqual(len(proof["outcomes"]), 8)
        self.assertTrue({*keyed.OPTIMAL, "host_sourceAnswer", "host_denseAnswer",
                         "exactResults", "host_exactResults"} <= proof["axioms"].keys())
        self.assertIn("KeyedOptimal", proof["libraries"])
        self.assertEqual(check(pair, saved=report, pin=report["id"]), report)
        r = receipt(*pair)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            verify(*pair, r, r["receipt"], saved=report, pin=report["id"])
        proof["answer"]["point"] = [1,0,0]
        del report["id"]
        report["id"] = identity(OPTIMUM, report)
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            check(pair, saved=report, pin=report["id"])

    def test_negative_rational_and_reordered_names(self):
        raw, data = inputs("blend")
        spec = json.loads(raw)
        spec["decisions"] = dict(reversed(list(spec["decisions"].items())))
        spec["objective"] = ["-", 0, spec["objective"]]
        report = check((json.dumps(spec), data), rational=True)
        self.assertEqual(report["schema"], RATIONAL_OPTIMUM)
        self.assertEqual(report["proof"]["answer"],
                         dict(status="optimal", point=[3,2], numerator=-16, denominator=21))

    def test_infeasibility_requires_the_entire_box(self):
        report = check(guarded())
        self.assertEqual(report["comparison"]["feasible"], 0)
        self.assertEqual(report["proof"]["answer"], dict(status="infeasible"))
        self.assertEqual(len(report["proof"]["outcomes"]), 4)

    def test_empty_decision_is_a_witness_and_tiny_gains_are_exact(self):
        spec = dict(schema="orproof.finite.v1", sets={}, params={}, decisions={},
                    assumptions=[], constraints=[], direction="maximize", objective=-4)
        proof = check((json.dumps(spec), "{}"))["proof"]
        self.assertEqual(proof["answer"], dict(status="optimal", point=[], numerator=-4, denominator=1))
        d = 10**20
        spec.update(decisions=dict(k=dict(type="Nat", domain=[0,1])),
                    objective=["+", 1, ["*", "k", {"rat":[1,d]}]])
        proof = check((json.dumps(spec), "{}"), rational=True)["proof"]
        self.assertEqual(proof["answer"], dict(status="optimal", point=[1], numerator=d+1, denominator=d))

    def test_kernel_rejects_suboptimal_infeasible_and_mispriced_witnesses(self):
        pair = inputs("selection")
        r = receipt(*pair)
        ir, values = keyed.reify(r)
        source = keyed.generate(*pair, ir, values, r["decisions"])
        for answer in (dict(status="infeasible"),
                       dict(status="optimal", point=[1,0,0], numerator=2, denominator=1),
                       dict(status="optimal", point=[0,1,0], numerator=12, denominator=1),
                       dict(status="optimal", point=[0,0,1], numerator=6, denominator=2)):
            module = keyed.add_optimum(source, answer)
            status, _, log = kernel.check_module(kernel.ROOT, module, (*keyed.AUDITS, *keyed.OPTIMAL))
            self.assertNotEqual(status, "accepted", log)
            self.assertIn("is false", log)

    def test_independent_source_rejects_a_different_tied_witness(self):
        pair = inputs("assignment")
        other = dict(status="optimal", point=[3,1], numerator=5, denominator=1)
        with patch.object(keyed, "optimum_answer", return_value=other):
            with self.assertRaisesRegex(Diagnostic, "/answer"):
                check(pair)

    def test_host_rejects_switching_only_the_dense_witness(self):
        pair = inputs("assignment")
        original = keyed.add_optimum

        def changed(module, answer):
            source = original(module, answer)
            start = source.index("theorem denseAnswer")
            wrong = source[:start] + source[start:].replace("[1, 3]", "[3, 1]")
            self.assertNotEqual(source, wrong)
            return wrong

        with patch.object(keyed, "add_optimum", side_effect=changed):
            with self.assertRaisesRegex(Diagnostic, "E_PROOF"):
                check(pair)
