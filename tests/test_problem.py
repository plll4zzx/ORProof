from dataclasses import FrozenInstanceError
from pathlib import Path
import unittest

from core.math import Diagnostic, load
from core.problem import declare

SOURCE = Path(__file__).resolve().parents[1] / "examples/two_machines.json"


class ProblemTests(unittest.TestCase):
    def setUp(self):
        self.spec = load(SOURCE)
        self.problem = declare(self.spec)

    def test_immutable_multi_binding(self):
        p = self.problem
        original_id = p.id
        data = {"n": 3, "p": [2, 2, 2]}
        first = p.bind(data)
        data["p"][1] = 88
        second = p.bind({"p": [3, 3, 2, 2, 2], "n": 5})
        self.spec["objective"][1][1] = "changed"
        self.assertEqual(first.evaluate({"m": [1, 0, 0]}).objective, 4)
        self.assertEqual(second.evaluate({"m": [1, 1, 0, 0, 0]}).objective, 6)
        self.assertIs(first.problem, second.problem)
        self.assertNotEqual(first.id, second.id)
        self.assertEqual(p.id, original_id)
        self.assertEqual(p.objective.args[0].op, "sum")
        with self.assertRaises(FrozenInstanceError):
            first.problem.direction = "maximize"

    def test_empty_dimension(self):
        empty = self.problem.bind({"n": 0, "p": []})
        self.assertEqual(empty.evaluate({"m": []}).objective, 0)

    def test_bad_inputs(self):
        for data, code, path in [
            ({"n": 3, "p": [1, 2]}, "E_SHAPE", "/data/p"),
            ({"n": -1, "p": []}, "E_RANGE", "/data/n"),
            ({"n": 1, "p": [True]}, "E_TYPE", "/data/p/0"),
            ({"n": 1, "p": [1.0]}, "E_TYPE", "/data/p/0"),
            ({"n": 1}, "E_MISSING", "/data/p"),
            ({"n": 0, "p": [], "extra": 1}, "E_UNKNOWN", "/data/extra"),
        ]:
            with self.subTest(data=data), self.assertRaises(Diagnostic) as err:
                self.problem.bind(data)
            self.assertEqual((err.exception.code, err.exception.path), (code, path))
        instance = self.problem.bind({"n": 1, "p": [2]})
        with self.assertRaises(Diagnostic) as err:
            instance.evaluate({"m": [2]})
        self.assertEqual(err.exception.path, "/point/m/0")

    def test_assumption_and_constraint(self):
        self.spec["assumptions"] = [["<", 0, "n"]]
        self.spec["constraints"] = [["==", ["at", "m", 0], 1]]
        p = declare(self.spec)
        with self.assertRaisesRegex(Diagnostic, "E_ASSUMPTION"):
            p.bind({"n": 0, "p": []})
        instance = p.bind({"n": 1, "p": [2]})
        self.assertFalse(instance.evaluate({"m": [0]}).feasible)
        self.assertTrue(instance.evaluate({"m": [1]}).feasible)
        self.spec["assumptions"] = self.spec["constraints"]
        with self.assertRaisesRegex(Diagnostic, "E_UNBOUND"):
            declare(self.spec)

    def test_semantic_changes(self):
        self.spec["params"] = dict(reversed(list(self.spec["params"].items())))
        self.assertEqual(declare(self.spec).id, self.problem.id)
        self.spec["direction"] = "maximize"
        self.assertNotEqual(declare(self.spec).id, self.problem.id)
        self.spec["params"]["p"][1] = "m"
        with self.assertRaisesRegex(Diagnostic, "E_DIMENSION"):
            declare(self.spec)
