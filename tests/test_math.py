from fractions import Fraction
import unittest

from core.math import Diagnostic, Vector, elaborate, loads, substitute


class MathTests(unittest.TestCase):
    def error(self, code, path, fun, *args):
        with self.assertRaises(Diagnostic) as caught:
            fun(*args)
        self.assertEqual((caught.exception.code, caught.exception.path), (code, path))

    def test_exact(self):
        a = elaborate({"rat": [2, -6]}, {})
        self.assertEqual(a.evaluate({}), Fraction(-1, 3))
        self.assertEqual(a.id, elaborate({"rat": [-1, 3]}, {}).id)
        self.assertEqual(elaborate(["-", 0, 8], {}).evaluate({}), -8)
        self.assertEqual(elaborate(["+", {"rat": [1, 3]}, 2], {}).evaluate({}), Fraction(7, 3))
        self.error("E_ZERO", "/term/rat/1", elaborate, {"rat": [1, 0]}, {})
        self.error("E_TERM", "/term", elaborate, 1.25, {})
        self.error("E_TYPE", "/term/2", elaborate, ["+", 1, True], {})

    def test_strict_input(self):
        self.error("E_EXACT", "/p/0", loads, '{"p":[0.0]}')
        self.error("E_EXACT", "/p", loads, '{"p":NaN}')
        self.error("E_DUPLICATE", "/a/p", loads, '{"a":{"p":1,"p":2}}')
        self.error("E_UNBOUND", "/term/2", elaborate, ["*", 1, "x"], {})
        self.error("E_OPERATOR", "/term/0", elaborate, ["exec", 0, 0], {})

    def test_alpha_equivalence_and_shadowing(self):
        def nested(i, j):
            return elaborate(["sum", i, 3, ["sum", j, 2, ["-", i, j]]], {})
        a, b = nested("i", "j"), nested("x", "y")
        self.assertEqual(a.id, b.id)
        self.assertEqual(a.evaluate({}), 3)
        shadow = nested("i", "i")
        self.assertNotEqual(a.id, shadow.id)
        self.assertEqual(shadow.evaluate({}), 0)
        self.assertEqual(a.id, elaborate(["sum", "i", 3, ["sum", "j", 2, ["-", "i", "j"]]],
                                         {}, path="/other").id)

    def test_no_capture(self):
        t = elaborate(["sum", "i", 3, "x"], {"x": "Nat"})
        global_i = elaborate("i", {"i": "Nat"})
        self.assertEqual(substitute(t, "x", global_i).evaluate({"i": 4}), 12)
        dangling = elaborate(["sum", "i", 3, "i"], {}).args[1]
        self.error("E_CAPTURE", "/term/3", substitute, t, "x", dangling)

    def test_index_and_short_circuit(self):
        symbols = {"xs": Vector(0, "Nat")}
        for index in [-1, 0]:
            t = elaborate(["at", "xs", index], symbols)
            self.error("E_INDEX", "/term/2", t.evaluate, {"xs": ()})
        t = elaborate(["and", False, ["<", ["at", "xs", 0], 1]], symbols)
        self.assertFalse(t.evaluate({"xs": ()}))
        self.assertEqual(elaborate(["sum", "i", 0, ["at", "xs", "i"]], symbols)
                         .evaluate({"xs": ()}), 0)
