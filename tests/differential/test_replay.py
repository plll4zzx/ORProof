import unittest

from .replay import run


class CrossCheck(unittest.TestCase):
    def test_all_points(self):
        report = run()
        self.assertEqual(report["failed"], 0)
        self.assertEqual(len(report["invalid"]), 3)
        self.assertTrue(all(r["matched"] for r in report["invalid"]))
        a, b = report["cases"][:2]
        self.assertEqual(a["problem"], b["problem"])
        self.assertNotEqual(a["instance"], b["instance"])
        for case, count, optimum in [(a, 8, 4), (b, 32, 6)]:
            self.assertEqual(len(case["rows"]), count)
            self.assertEqual(min(r["actual"]["objective"] for r in case["rows"]), optimum)
            for row in case["rows"]:
                self.assertEqual(row["actual"], row["expected"])
                self.assertEqual(row["actual"], row["independent"])
                self.assertEqual(row["actual"], row["adapter"])

    def test_knapsack(self):
        cases = run()["cases"][2:]
        self.assertEqual(len({c["problem"] for c in cases}), 1)
        self.assertEqual(len({c["instance"] for c in cases}), 4)
        for case, n, optimum in zip(cases, [32, 1, 4, 8], [15, 0, 0, 5]):
            self.assertEqual(len(case["rows"]), n)
            feasible = []
            for row in case["rows"]:
                self.assertEqual(row["actual"], row["independent"])
                if case["legacy"]:
                    self.assertEqual(row["actual"], row["adapter"])
                    self.assertEqual(row["actual"], row["expected"])
                if row["actual"]["feasible"]:
                    feasible.append(row["actual"]["objective"])
            self.assertEqual(max(feasible), optimum)
        self.assertFalse(cases[0]["rows"][-1]["actual"]["feasible"])
