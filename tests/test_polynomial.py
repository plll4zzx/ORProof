"""Independent exact checks for the real-interval solver, before Mathlib."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.analysis.polynomial import propose
from core.math import Diagnostic, canonical, identity
from formal.polynomial import check, generate
from frontends import polynomial as app
from tests.test_scopes import example


def task(cs, bounds, direction="minimize", convex=False):
    scope, _ = example("quadratic" if convex else "quartic")
    scope["model"].update(coefficients=cs, interval=bounds, direction=direction)
    return scope


class Polynomial(TestCase):
    def test_no_guess_required(self):
        for name, point, value in [("quartic", -1, 0), ("quadratic", 1, 1)]:
            scope, candidate = example(name)
            sol = propose(scope)
            self.assertEqual((sol["point"], sol["value"]), ({"rat": [point, 1]}, {"rat": [value, 1]}))
            self.assertEqual(sol, propose(scope, candidate))
            _, names, result = generate(scope, candidate, sol)
            self.assertIn("optimum", names)
            self.assertEqual(result, "refuted" if name == "quartic" else "proved")

    def test_quadratics_against_projected_vertex(self):
        for a, b, c in product(range(1, 4), range(-4, 5), range(-1, 2)):
            for lo, hi in [(None, None), (-1, 2), (1, None), (None, -1), (3, 3)]:
                scope = task([c, b, a], [lo, hi], convex=True)
                sol = propose(scope)
                x = Fraction(-b, 2*a)
                if lo is not None:
                    x = max(x, Fraction(lo))
                if hi is not None:
                    x = min(x, Fraction(hi))
                self.assertIsNotNone(sol["pieces"])
                self.assertEqual(sol["point"], canonical(x))
                self.assertEqual(sol["value"], canonical(a*x*x + b*x + c))
                check(scope, None, sol)

    def test_missing_extra_reversed_and_false_pieces(self):
        scope, candidate = example("quartic")
        for change in ("missing", "order", "gap", "false", "negative", "end", "extra", "value"):
            sol = propose(scope)
            parts = sol["pieces"]
            if change == "missing":
                parts.pop(1)
            elif change == "order":
                parts.reverse()
            elif change == "gap":
                parts[1]["interval"][0] = 0
            elif change == "false":
                parts[0]["weights"][1] = 13
            elif change == "negative":
                parts[1]["weights"][0] = -1
            elif change == "end":
                parts.pop()
            elif change == "extra":
                parts[0]["unchecked"] = 1
            else:
                sol["value"] = 1
            with self.subTest(change=change), self.assertRaises(Diagnostic):
                generate(scope, candidate, sol)

    def test_no_global_upgrade_from_a_witness(self):
        for cs, bounds in [([0, -1], [0, None]), ([2, 0, -3, 0, 1], [-2, 2])]:
            scope = task(cs, bounds)
            sol = propose(scope)
            self.assertIsNone(sol["pieces"])
            _, names, result = generate(scope, None, sol)
            self.assertNotIn("optimum", names)
            self.assertIsNone(result)

    def test_sign_domain_and_requested_quantifier_are_preserved(self):
        scope, candidate = example("quadratic")
        sol = propose(scope)
        for key, value, code in [("coefficients", [0, 0, -1], "E_CONVEXITY"),
                                 ("direction", "maximize", "E_EVIDENCE"),
                                 ("interval", [2, None], "E_SCOPE"),
                                 ("claim", "stationary", "E_CAPABILITY")]:
            changed = deepcopy(scope)
            changed["model"][key] = value
            with self.subTest(key=key), self.assertRaisesRegex(Diagnostic, code):
                generate(changed, candidate, sol)
            if key != "direction":
                with self.assertRaisesRegex(Diagnostic, code):
                    propose(changed, candidate)
            else:
                self.assertIsNone(propose(changed, candidate)["pieces"])

    def test_claims_and_search_budget(self):
        for cs, convex, code in [([1]*10, False, "E_CAPABILITY"), ([0, 1, 2, 3], True, "E_CAPABILITY"),
                                 ([1 << 70, 0, 1], True, "E_BUDGET")]:
            with self.assertRaisesRegex(Diagnostic, code):
                propose(task(cs, [0, 1], convex=convex))

    def test_dependency_inventory_requires_the_loaded_modules_and_origins(self):
        with TemporaryDirectory() as tmp:
            roots = {name: Path(tmp).resolve()/name for name in ("lean", "mathlib", "ORProofF0")}
            lines = ["ORPROOF_COUNT 4"]
            for name, owner in [("Init.Prelude", "lean"), ("ORProof.Audit", "ORProofF0"),
                                ("Mathlib.Analysis.Convex.Function", "mathlib"),
                                ("Mathlib.Analysis.Calculus.Deriv.Pow", "mathlib")]:
                path = roots[owner] / (name.replace(".", "/") + ".olean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(name.encode())
                lines.append(f"ORPROOF_IMPORT {name} {path}")
            inventory = app.module_inventory("\n".join(lines), roots)
            for rows in (lines[1:], lines + lines[-1:], ["ORPROOF_COUNT 3", *lines[1:-1]],
                         lines[:-1] + [lines[-1].replace("Deriv.Pow", "Deriv.Add")]):
                with self.assertRaises(Diagnostic):
                    app.module_inventory("\n".join(rows), roots)
            path.write_bytes(b"other")
            self.assertNotEqual(inventory, app.module_inventory("\n".join(lines), roots))

    def test_replay_reconstructs_without_search_and_pins_original_bytes(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"scope.json"
            path.write_bytes(b'{"model":1}')
            scope, witness, binding = app.inputs(path, None)
            saved = dict(schema=app.SCHEMA, binding=binding, environment=dict(baseline="pin"),
                         certificate={}, conclusion="global_optimum")
            digest = identity(app.SCHEMA, saved)
            with patch.object(app, "propose", side_effect=AssertionError), patch.object(
                    app, "certify", return_value=saved) as certify:
                self.assertEqual(app.replay(scope, witness, binding, "pin", saved, digest), saved)
                forged = dict(saved, conclusion="other")
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    app.replay(scope, witness, binding, "pin", forged, identity(app.SCHEMA, forged))
                path.write_bytes(b'{"model":1}\n')
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    app.replay(*app.inputs(path, None), "pin", saved, digest)
                self.assertEqual(certify.call_count, 2)
