"""Independent small-instance oracle and kernel refusal paths for lexicographic repair."""
from copy import deepcopy
from itertools import product
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from formal import kernel, repair
from frontends.capacity_repair import prepare, evaluate
from library.flow import Arc, Network
from library.flow_priority import assess

TASK = Path(__file__).resolve().parents[1]/"examples/production/task.json"


def exhaustive(spec, name):
    """Only order quantities and raw business rules. No flow, decoding or compiled terms."""
    row = spec["scenarios"][name]
    width = len(row["capacity"])
    options = [[x for x in product(range(n+1), repeat=width) if sum(x) == n] for n in spec["demand"]]
    best = None
    for point in product(*options):
        used = list(map(sum, zip(*point)))
        if any(x > cap for x, cap in zip(used, row["capacity"])):
            continue
        if any(v < spec["locked"][i][j] or (v and spec["shifts"][j] > spec["deadlines"][i])
               for i, line in enumerate(point) for j, v in enumerate(line)):
            continue
        costs = [x*p for x,p in zip(used, row["price"])]
        moved = sum(abs(v-spec["baseline"][i][j]) for i,line in enumerate(point)
                    for j,v in enumerate(line))//2
        rank = [sum(c for c, cap in zip(costs, spec["purchase_limits"]) if cap), sum(costs), moved]
        if best is None or rank < best:
            best = rank
    return best


class Procurement(TestCase):
    def setUp(self):
        self.spec = load(TASK)

    def test_all_offers_against_raw_order_enumeration(self):
        original = deepcopy(self.spec)
        for name in ("repair1", "repair2", "reprice", "late"):
            with self.subTest(name=name):
                plan, _, _ = prepare(self.spec, name)
                result = evaluate(self.spec, name, plan["id"])
                self.assertEqual(result["release"], "withheld")
                self.assertEqual(result["authorization"], "pending")
                self.assertIsNone(exhaustive(self.spec, self.spec["scenarios"][name]["parent"]))
                self.assertEqual((result["candidate"] or {}).get("score"), exhaustive(self.spec, name))
                for key in ("before", "after"):
                    proof = result[key]["proof"]
                    self.assertEqual(proof["status"], "kernel_checked")
                    self.assertTrue(set(repair.RULES) <= proof["axioms"].keys())
                if name == "late":
                    self.assertEqual(result["after"]["result"]["shortage"], 1)
                    cut = result["after"]["cut_labels"]
                    self.assertEqual(cut["orders"], ["H"])
                    self.assertEqual(cut["buckets"], ["N1", "X1"])
                    self.assertEqual(cut["irreducible"], "open")
                else:
                    candidate = result["candidate"]
                    self.assertEqual(candidate["original_failed"], ["BR02"])
                    self.assertNotIn(candidate["name"], self.spec["scenarios"])
                    self.assertEqual(candidate["scenario"]["authorization"], "pending")
        self.assertEqual(self.spec, original)

    def test_new_quote_or_rule_cannot_reuse_old_plan(self):
        plan = prepare(self.spec, "repair2")[0]
        with patch("library.flow_priority.solve", side_effect=AssertionError):
            for other in ("reprice", "late"):
                with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                    evaluate(self.spec, other, plan["id"])
            for key, val, code in (("price", [2, 1, 7, 3], "E_SCOPE"),
                                   ("capacity", [1, 3, 2, 3], "E_PURCHASE"),
                                   ("authorization", "approved", "E_AUTHORITY")):
                spec = deepcopy(self.spec)
                spec["scenarios"]["repair2"][key] = val
                with self.assertRaisesRegex(Diagnostic, code):
                    evaluate(spec, "repair2", plan["id"])
            self.spec["rules"]["BR03"]["approval"] = "unconfirmed"
            with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
                evaluate(self.spec, "repair2", plan["id"])

    def test_replay_cannot_search_or_trust_a_saved_score(self):
        plan = prepare(self.spec, "repair2")[0]["id"]
        actual = evaluate(self.spec, "repair2", plan)
        saved = deepcopy(actual)
        saved["candidate"]["score"][0] = 0
        with patch("library.flow_priority.solve", side_effect=AssertionError):
            self.assertEqual(evaluate(self.spec, "repair2", plan, saved=saved), actual)
            saved["before"]["evidence"]["cut"] = []
            with self.assertRaisesRegex(Diagnostic, "E_CUT"):
                evaluate(self.spec, "repair2", plan, saved=saved)
            del saved["before"]["evidence"]
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                evaluate(self.spec, "repair2", plan, saved=saved)

    def test_nonzero_lower_and_primary_beats_cheaper_secondary(self):
        network = Network((3, -3), (Arc(0, 1, 1, 3, 0), Arc(0, 1, 0, 2, 200)))
        report = assess(network, [1, 0])
        self.assertEqual((report["weight"], report["result"]["priority"], report["result"]["secondary"]),
                         (401, 1, 400))
        for fees in ([True, 0], [-1, 0], [1]):
            with self.assertRaisesRegex(Diagnostic, "E_COST"):
                assess(network, fees)
        for n in (0, 1, 2, 3):
            net = Network((n, -n), network.arcs)
            for fees in product(range(3), repeat=2):
                solutions = [(a*fees[0]+b*fees[1], 200*b) for a in range(1, 4)
                             for b in range(3) if a+b == n]
                result = assess(net, fees)["result"]
                if not solutions:
                    self.assertEqual(result["status"], "infeasible")
                else:
                    self.assertEqual((result["priority"], result["secondary"]), min(solutions))

    def test_kernel_rejects_wrong_cut_and_nonminimal_flow(self):
        network = Network((1, -1), (Arc(0, 1, 0, 1, 0), Arc(0, 1, 0, 1, 1)))
        report = assess(network, [1, 0])
        proof = repair.check(network, [1, 0], report)
        self.assertIn("minimumPlan", proof["axioms"])
        code, names = repair.render(network, [1, 0], report)
        wrong = code.replace("List Int := [0, 1]", "List Int := [1, 0]")
        self.assertNotEqual(wrong, code)
        self.assertNotEqual(kernel.audited_module(kernel.ROOT, wrong, names)[0], "accepted")
        net = Network((3, -3), network.arcs)
        cut = assess(net, [1, 0])
        cut["result"]["shortage"] += 1
        with self.assertRaisesRegex(Diagnostic, "E_PROOF"):
            repair.check(net, [1, 0], cut)
