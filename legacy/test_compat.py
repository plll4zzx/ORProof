"""Compatibility contract for certificates shipped with ORProof 0.1."""
import unittest
from pathlib import Path

from orproof import Model, load, main, solve, verify


class LegacyCertificates(unittest.TestCase):
    def test_all_shipped_certificates(self):
        expected = {
            "knapsack": ((12, 27), (15, 15)),
            "schedule": ((3, 7), (6, 6)),
            "tsp": ((7, 35), (34, 34)),
            "impossible": (None, None),
        }
        for name, pairs in expected.items():
            model_path = f"models/{name}.orp"
            model = Model(Path(model_path).read_text(encoding="utf8"))
            for mode, pair in zip(("fast", "exact"), pairs):
                with self.subTest(name=name, mode=mode):
                    path = f"results/{name}-{mode}.json"
                    result = main(["verify", model_path, path])
                    if pair is None:
                        self.assertEqual(result, {"status": "infeasible"})
                    else:
                        self.assertEqual((result["lower"], result["upper"]), pair)
                        self.assertEqual(
                            result["status"], "optimal" if pair[0] == pair[1] else "feasible"
                        )
                    cert, _ = solve(model, load(f"algorithms/{mode}.json"))
                    self.assertEqual(cert, load(path))

    def test_reject_tampering(self):
        model = Model(Path("models/schedule.orp").read_text(encoding="utf8"))
        cert = load("results/schedule-fast.json")
        for invalid in [
            dict(cert, tree=[cert["tree"][0], cert["tree"][1][:-1]]),
            dict(cert, point={**cert["point"], "m[0]": 2}),
            dict(cert, lower=7),
            dict(cert, tree="cut"),
        ]:
            with self.assertRaises(ValueError):
                verify(model, invalid)
