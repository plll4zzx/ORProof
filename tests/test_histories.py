"""Cross-check causal policy coverage and try corrupting the generated proof inputs."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from unittest import TestCase
from unittest.mock import patch

from core.analysis.histories import compile_scope, execute, reconstruct, solve
from core.math import Diagnostic, identity
from formal import histories, kernel
from frontends import histories as cli
from tests.test_scopes import example, rat


def verify(scope, candidate=None):
    rows = solve(scope, candidate)
    proof = histories.certify(json.dumps(scope), json.dumps(candidate) if candidate else None, rows)
    return rows, proof


class HistoryChecks(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.Histories").check_returncode()

    def reject_in_kernel(self, scope, rows, rejected, *, submitted=None, original=None):
        # Keep the proposal but bypass all host semantic and mathematical checks.
        domain, keys = compile_scope(scope if original is None else original)
        model = scope["model"]
        src, names = histories.render(json.dumps(scope), json.dumps(submitted) if submitted else None, keys,
                                      rows, domain.size, model["request"], model["aggregation"])
        status, axioms, log = kernel.audited_module(kernel.ROOT, src, names)
        self.assertNotEqual(status, "accepted", log[:600])
        for name in rejected:
            self.assertIn("sorryAx", axioms[name], log[:600])

    def test_two_stage_optimum_against_independent_enumeration(self):
        # One shared order and a separate rush quantity after each possible observation.
        values = {}
        for q, a, b in product(range(3), repeat=3):
            low = 3*q + 4*a
            high = 3*q + 4*b + 9*max(0, 2-q-b)
            values[q, a, b] = Fraction(low + 2*high, 3)
        self.assertEqual(min(values.values()), Fraction(16, 3))
        self.assertEqual([p for p, v in values.items() if v == min(values.values())], [(0, 0, 2)])
        s, c = example("two-stage")
        self.assertEqual(solve(s), solve(s, c))
        rows, proof = verify(s)
        self.assertEqual(rows[0]["table"], [0, 0, 2])
        self.assertEqual(rows[0]["value"], [[16, 3]])
        self.assertEqual(proof["policies"], 27)
        self.assertEqual(proof["information"]["order"]["classes"], [[0, 1]])
        self.assertEqual(proof["information"]["rush"]["classes"], [[0], [1]])
        self.assertTrue({"scalarOptimal", "keysAgree", "validMass", "ORProof.Histories.Model.coverage",
                         "ORProof.Histories.Model.released"} <= proof["axioms"].keys())
        self.assertEqual((proof["implementation_refinement"], proof["general_distribution"]), ("open", "open"))

    def test_policy_keys_ignore_future_and_repeated_histories(self):
        s, _ = example("two-stage")
        m = s["model"]
        m["observations"]["future"] = 2
        m["histories"].append(deepcopy(m["histories"][1]))
        for i, w in enumerate(m["histories"]):
            w["values"]["future"] = i
            w["probability"] = rat(1, 3)
        rows, proof = verify(s)
        self.assertEqual((proof["policies"], len(proof["keys"])), (27, 3))
        self.assertEqual(proof["information"]["rush"]["classes"], [[0], [1, 2]])
        self.assertEqual(rows[0]["outcomes"][1], rows[0]["outcomes"][2])
        domain, keys = compile_scope(s)
        with self.assertRaisesRegex(Diagnostic, "E_ACTION"):
            execute(domain, keys, [True, 0, 2])
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            execute(domain, keys, [0, 2])

    def test_future_order_is_cheaper_but_illegal(self):
        s, c = example("two-stage")
        c["policies"][0][1] = dict(order=2, rush=0)
        with self.assertRaisesRegex(Diagnostic, "E_FUTURE"):
            solve(s, c)
        rows = solve(s)
        self.reject_in_kernel(s, rows, ["boundSubmission"], submitted=c)
        rows[0]["outcomes"][1] = [["order", 2], ["rush", 0]]
        rows[0]["value"] = [[4, 1]]
        self.reject_in_kernel(s, rows, ["verified", "allAnswers", "scalarOptimal"], submitted=c)

    def test_invalid_mass_even_at_unchanged_constant_value(self):
        s, _ = example("expected")
        s["model"]["objectives"][0]["term"] = 0
        bad = deepcopy(s)
        bad["model"]["histories"][1]["probability"] = rat(1, 4)
        with self.assertRaisesRegex(Diagnostic, "E_MASS"):
            solve(bad)
        self.reject_in_kernel(bad, solve(s), ["validMass", "verified"], original=s)
        bad["model"]["histories"][0]["probability"] = rat(-1, 4)
        bad["model"]["histories"][1]["probability"] = rat(5, 4)
        self.reject_in_kernel(bad, solve(s), ["validMass", "verified"], original=s)

    def test_worst_loss_and_later_release(self):
        s, c = example("online")
        rows, proof = verify(s, c)
        self.assertEqual(rows[0]["value"], [[1, 1]])
        self.assertEqual(proof["competitive_ratio"], "open")
        late = deepcopy(s)
        late["model"]["decisions"]["q"]["stage"] = 1
        flexible, p = verify(late)
        self.assertEqual((p["policies"], flexible[0]["value"]), (9, [[0, 1]]))
        self.reject_in_kernel(late, rows, ["keysAgree", "policyCount", "verified"], original=s)
        self.reject_in_kernel(s, flexible, ["verified"])

    def test_complete_and_singleton_requests_are_distinct(self):
        s, c = example("inventory")
        rows, proof = verify(s, c)
        self.assertEqual([r["value"] for r in rows],
                         [[[0, 1], [1, 1]], [[1, 2], [1, 2]], [[1, 1], [0, 1]]])
        self.assertIn("allValues", proof["axioms"])
        c["policies"].pop()
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            solve(s, c)
        self.reject_in_kernel(s, rows[:2], ["verified", "allValues"], submitted=c)
        self.reject_in_kernel(s, [rows[0], rows[0], rows[2]], ["verified", "allValues"])
        s["model"]["request"] = "efficient_point"
        one, p = verify(s, dict(policies=c["policies"][:1]))
        self.assertEqual(one, rows[:1])
        self.assertNotIn("allValues", p["axioms"])

    def test_mixed_directions_rational_terms_and_negative_costs(self):
        s, c = example("inventory")
        m = s["model"]
        m["objectives"][1]["direction"] = "maximize"
        with self.assertRaisesRegex(Diagnostic, "E_DOMINATED"):
            solve(s, c)
        rows, _ = verify(s)
        self.assertEqual([r["table"] for r in rows], [[0]])
        s, _ = example("online")
        m = s["model"]
        m["objectives"] = [dict(direction="maximize", term=["min", -1, ["-", "q", ["*", "D", rat(4, 3)]]])]
        rows, _ = verify(s)
        self.assertEqual((rows[0]["table"], rows[0]["value"]), ([2], [[-1, 1]]))

    def test_tied_policies_and_changed_objective(self):
        s, c = example("expected")
        rows, proof = verify(s, c)
        self.assertEqual(len(rows), 3)
        self.assertIn("boundSubmission", proof["axioms"])
        s["model"]["objectives"][0]["term"] = "q"
        self.reject_in_kernel(s, rows, ["verified", "scalarOptimal"], submitted=c)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            reconstruct(s, c, rows)

    def test_altered_receipt_never_authorizes_a_different_answer(self):
        s, c = example("online")
        rows = solve(s, c)
        raw, submitted = json.dumps(s), json.dumps(c)
        with patch.object(cli.freeze, "verify", return_value=dict(status="unchanged")), patch.object(
                histories, "certify", return_value=dict(conclusion="optimum")):
            report, pin = cli.review(raw, submitted, "b")
            with patch.object(cli, "solve", side_effect=AssertionError):
                self.assertEqual(cli.review(raw, submitted, "b", saved=report, expected=pin), (report, pin))
                for args in [(raw+" ", submitted, "b"), (raw, submitted+" ", "b"), (raw, submitted, "other")]:
                    with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                        cli.review(*args, saved=report, expected=pin)
                wrong = dict(report, proof=dict(conclusion="global"))
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    cli.review(raw, submitted, "b", saved=wrong, expected=identity(cli.SCHEMA, wrong))
        rows[0]["value"][0][0] = 0
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            reconstruct(s, c, rows)
