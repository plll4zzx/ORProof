"""Public regressions for replacing a procedure and restricting a live action set."""
from itertools import product
from unittest import TestCase

from core.math import load
from core.program import run
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

EXAMPLES = ROOT/"examples/p7"
LOCATION = EXAMPLES/"location"
CENTER = "3c09837aa8a66ef8dffc2ddfa688622e1eb0aca8f1bc1048ba831fa0b4d45074"
COVER = "6528e26fad4ea47c992fa799300146b6e04d6d5e70af68fbdf505bdb8f4d7128"


def read(path):
    return path.read_text(encoding="utf8")


class ReuseExamples(TestCase):
    def test_algorithm_replacement_and_truncation(self):
        result, _ = family_evidence.review(read(LOCATION/"seek-task.json"), read(LOCATION/"seek-changes.json"),
                                           PIN, "CenterAuto.json", CENTER, shared=1)
        self.assertEqual(result["cold"], "identical_single_file")
        self.assertEqual(result["acceptance"], "open")
        graphs = result["revisions"]
        self.assertEqual([g["status"] for g in graphs], ["proved","proved","open"])
        self.assertEqual([g["execution_counts"]["steps"] for g in graphs], [13,8,7])
        self.assertEqual([len(g["goals"]) for g in graphs], [29,33,29])
        self.assertEqual(len({g["optimality"]["obligation"] for g in graphs}), 3)
        self.assertEqual(len({g["optimality"]["statement"] for g in graphs}), 1)
        root = "ORProof.Auto.sourceOptimal"
        self.assertEqual(graphs[-1]["failed_declarations"], [root])
        self.assertIn("sorryAx", graphs[-1]["diagnostic_audit"][root])
        self.assertTrue(all(h["same_instance_claim"] for h in result["task"]["history"]))
        self.assertEqual(result["task"]["proof"]["status"], "proved")
        first, second, third = result["reuse"]
        self.assertFalse(first["declarations"]["reused"])
        self.assertEqual(second["declarations"], third["declarations"])
        for row in (second,third):
            self.assertEqual(row["modules"][0], first["modules"][0])
            self.assertIn(root, row["declarations"]["rechecked"])
            self.assertLess(row["bytes_checked"], row["cold_bytes"])
        active = second["theorems"][root]
        self.assertEqual(set(active["reused"]), set(graphs[1]["dependencies"][root]))
        self.assertEqual(len(active["reused"]), 3)
        self.assertEqual({graphs[1]["goals"][k]["kind"] for k in active["goals"]},
                         {"termination","exit_coverage","feasibility","quality"})
        self.assertFalse(third["theorems"][root]["linked"])
        self.assertEqual(third["theorems"][root]["removed"], active["reused"])

    def test_compare_with_all_sites_including_negative_coordinates_and_ties(self):
        current = task.compile_task(ROOT, load(LOCATION/"seek-task.json"))
        chain = [current]
        for change in load(LOCATION/"seek-changes.json"):
            chain.append(chain[-1].revise(change))
        for i, current in enumerate(chain):
            failures = 0
            for a,b in product(range(-4,12), repeat=2):
                instance = current.instance.problem.bind(dict(a=a,b=b))
                result = run(current.revision.program, current.analysis, instance)
                x = result["output"]["point"]["x"]
                costs = [max(abs(x-a),abs(x-b)) for x in range(8)]
                self.assertIn(x, range(8))
                self.assertEqual(costs[x], result["exit"]["objective"])
                self.assertEqual(result["status"],
                                 "execution_checked" if costs[x] == min(costs) else "counterexample")
                failures += costs[x] > min(costs)
                if a == b == 7:
                    self.assertEqual(x, 6 if i == 2 else 7)
            self.assertEqual(failures, 124 if i == 2 else 0)

    def test_lost_action_with_same_answer_cannot_keep_any_family_link(self):
        example = EXAMPLES/"cover"
        result, _ = family_evidence.review(read(example/"task.json"), read(example/"remove.json"),
                                           PIN, "CoverFamily.json", COVER, shared=11)
        first, last = result["revisions"]
        self.assertEqual([first["status"],last["status"]], ["proved","open"])
        self.assertEqual(result["task"]["proof"]["status"], "proved")
        self.assertTrue(result["task"]["history"][0]["same_instance_claim"])
        self.assertFalse(first["goals"].keys() & last["goals"].keys())
        self.assertFalse(any("family" in g for g in last["goals"].values()))
        delta = result["reuse"][1]
        self.assertEqual(len(delta["declarations"]["reused"]), 87)
        self.assertEqual(len(delta["declarations"]["rechecked"]), 5)
        self.assertTrue(set(last["failed_declarations"]) <= set(delta["declarations"]["rechecked"]))
        self.assertEqual(set(delta["theorems"][first["theorem"]]["removed"]),
                         set(first["dependencies"][first["theorem"]]))
