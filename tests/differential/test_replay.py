import unittest

from .replay import run


class CrossCheck(unittest.TestCase):
    def test_all_points(self):
        report = run()
        self.assertEqual(report["failed"], 0)
        a, b = report["cases"]
        self.assertEqual(a["problem"], b["problem"])
        self.assertNotEqual(a["instance"], b["instance"])
        for case, count, optimum in [(a, 8, 4), (b, 32, 6)]:
            self.assertEqual(len(case["rows"]), count)
            self.assertEqual(min(r["actual"]["objective"] for r in case["rows"]), optimum)
            for row in case["rows"]:
                self.assertEqual(row["actual"], row["expected"])
                self.assertEqual(row["actual"], row["independent"])
