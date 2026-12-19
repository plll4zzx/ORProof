from pathlib import Path
import unittest

from core.contracts import check_exit, check_preconditions, declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.problem.domain import decision_domain
from frontends.contract import inspect

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"
MODEL = declare(load(EX / "two_machines.json"))
PACK = declare(load(EX / "knapsack.json"))
THREE = MODEL.bind(load(ROOT / "legacy/models/three_jobs.json"))
FIVE = MODEL.bind(load(ROOT / "legacy/models/five_jobs.json"))
ITEMS = PACK.bind(load(EX / "items.json"))
DECIDE = load(EX / "contracts/decision.json")
OPT = load(EX / "contracts/three.exit.json")


def solution(**point):
    return dict(kind="solution", point=point)


def host(instance, *goals, **options):
    spec = dict(DECIDE, stop="solution", guarantees=list(goals))
    return declare_contract(instance.problem, {**spec, **options}, [instance])


class ContractTests(unittest.TestCase):
    def test_reference_changes_outcome(self):
        spec = load(EX / "contracts/workload.json")
        c = declare_contract(MODEL, spec, [THREE])
        r = check_exit(c, THREE, OPT)
        self.assertEqual((r["status"], r["conclusion"]), ("refuted", "optimal"))
        self.assertEqual([g["status"] for g in r["goals"]], ["proved", "refuted"])
        self.assertEqual(r["goals"][1]["value"], {"rat": [3, 1]})
        spec["guarantees"][1]["amount"] = {"rat": [4, 3]}
        revised = declare_contract(MODEL, spec, [THREE])
        self.assertNotEqual(c.id, revised.id)
        self.assertEqual(check_exit(revised, THREE, OPT)["status"], "exit_checked")

    def test_hostile_bound(self):
        goal = dict(kind="ratio", amount=1, reference="lower", bound=5)
        r = check_exit(host(THREE, goal), THREE, OPT)
        self.assertEqual(r["status"], "blocked")
        self.assertEqual(r["goals"][0]["reason"], "invalid_bound")
        with self.assertRaisesRegex(Diagnostic, "E_CHOICE"):
            host(ITEMS, goal)
        with self.assertRaisesRegex(Diagnostic, "E_UNBOUND"):
            host(THREE, dict(goal, bound=["at", "m", 0]))
        with self.assertRaisesRegex(Diagnostic, "E_RANGE"):
            host(THREE, dict(goal, amount={"rat": [9, 10]}))

    def test_original_max_direction(self):
        # Taking only the last item yields 10, optimum is 15.
        point = solution(x=[0, 0, 0, 0, 1])
        c = host(ITEMS, dict(kind="ratio", amount={"rat": [3, 2]}, reference="optimum"),
                 dict(kind="additive", amount=5, reference="optimum"),
                 dict(kind="additive", amount=5, reference="upper", bound=16))
        r = check_exit(c, ITEMS, point)
        self.assertEqual([g["status"] for g in r["goals"]], ["proved", "proved", "refuted"])
        self.assertEqual(r["objective"], 10)
        self.assertEqual(check_exit(c, ITEMS, solution(x=[1] * 5))["failed"], ["/constraints/0"])

    def test_zero_and_negative(self):
        zero = MODEL.bind({"n": 0, "p": []})
        g = dict(kind="ratio", amount=2, reference="optimum")
        self.assertEqual(check_exit(host(zero, g), zero, solution(m=[]))["status"], "exit_checked")
        item = PACK.bind(dict(n=1, capacity=1, w=[1], v=[-1]))
        self.assertEqual(check_exit(host(item, g), item, solution(x=[0]))["status"], "blocked")
        a = dict(kind="additive", amount=1, reference="optimum")
        self.assertEqual(check_exit(host(item, a), item, solution(x=[1]))["status"], "exit_checked")

    def test_finite_preconditions(self):
        c = declare_contract(MODEL, dict(DECIDE, scope="finite"), [THREE, FIVE])
        report = check_preconditions(c, [["<", "n", 4]])
        self.assertEqual(report["status"], "refuted")
        self.assertEqual(report["goals"][0]["instance"], FIVE.id)
        self.assertEqual(check_preconditions(c, [["<", 0, "n"]])["status"], "proved")
        with self.assertRaisesRegex(Diagnostic, "E_UNBOUND"):
            check_preconditions(c, [["==", ["at", "m", 0], 1]])
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            inspect(MODEL, dict(DECIDE, scope="finite"), [dict(THREE.parameters), dict(FIVE.parameters)],
                    [OPT], [])

    def test_no_family_promotion(self):
        family = dict(DECIDE, scope="family")
        c = declare_contract(MODEL, family)
        self.assertEqual(check_preconditions(c, [["<", 0, "n"]])["status"], "open")
        r = inspect(MODEL, family, [dict(THREE.parameters)], [OPT], [])
        self.assertEqual((r["status"], r["program_correctness"]), ("examples_only", "open"))
        bad = inspect(MODEL, family, [dict(THREE.parameters)], [OPT], [["<", 3, "n"]])
        self.assertEqual(bad["preconditions"]["status"], "refuted")
        self.assertEqual(bad["preconditions"]["goals"][0]["instance"], THREE.id)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            declare_contract(MODEL, family, [THREE])

    def test_cannot_change_host(self):
        c = declare_contract(MODEL, DECIDE, [THREE])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            check_exit(c, FIVE, OPT)
        with self.assertRaisesRegex(Diagnostic, "E_SUBJECT"):
            check_exit(c, ITEMS, OPT)
        with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
            check_exit(c, THREE, {**OPT, "guarantees": []})
        with self.assertRaisesRegex(Diagnostic, "E_GUARANTEE"):
            declare_contract(MODEL, dict(DECIDE, guarantees=[dict(kind="feasible")]), [THREE])
        low = check_exit(c, THREE, solution(m=[0, 0, 0]))
        self.assertEqual(low["goals"][0]["reason"], "better_solution")
        for changes in (dict(actions="fixed"), dict(steps=10), dict(scope="finite")):
            self.assertNotEqual(c.id, declare_contract(MODEL, dict(DECIDE, **changes), [THREE]).id)

    def test_nonworse_is_pointwise(self):
        # The total improves by 4, yet the three-job case regresses by 2.
        baseline = dict(kind="nonworse", version="v1",
                        points=[{"m": [1, 0, 0]}, {"m": [0] * 5}])
        spec = dict(DECIDE, scope="finite", stop="solution", guarantees=[baseline])
        r = inspect(MODEL, spec, [dict(THREE.parameters), dict(FIVE.parameters)],
                    [solution(m=[0] * 3), solution(m=[1, 1, 0, 0, 0])], [])
        self.assertEqual([e["status"] for e in r["exits"]], ["refuted", "exit_checked"])
        self.assertEqual(r["status"], "refuted")
        baseline["version"] = "v2"
        self.assertNotEqual(r["contract"], declare_contract(MODEL, spec, [THREE, FIVE]).id)
        with self.assertRaisesRegex(Diagnostic, "E_BASELINE"):
            host(ITEMS, dict(baseline, points=[dict(x=[1] * 5)]))

    def test_neighborhood_changes(self):
        # Dropping a weight-9 item is unprofitable alone. Replacing it by three items helps.
        point = solution(x=[0, 0, 0, 0, 1])
        c = host(ITEMS, dict(kind="local", hamming=1), dict(kind="local", hamming=4))
        r = check_exit(c, ITEMS, point)
        self.assertEqual([g["status"] for g in r["goals"]], ["proved", "refuted"])

    def test_empty_feasible_set(self):
        spec = load(EX / "two_machines.json")
        spec["constraints"] = [False]
        p = declare(spec)
        instance = p.bind(dict(THREE.parameters))
        c = declare_contract(p, DECIDE, [instance])
        self.assertEqual(check_exit(c, instance, dict(kind="infeasible"))["conclusion"], "infeasible")
        r = check_exit(declare_contract(MODEL, DECIDE, [THREE]), THREE, dict(kind="infeasible"))
        self.assertEqual(r["reason"], "feasible_witness")

    def test_partial_without_lost_points(self):
        instance = MODEL.bind(dict(n=2, p=[1, 1]))
        goal = dict(kind="optimal")
        c = host(instance, goal, stop="bounded", steps=3)
        exit_ = dict(kind="partial", incumbent=dict(m=[0, 0]), lower=1, upper=2,
                     frontier=[dict(m=[1, 0]), dict(m=[0, 1])])
        r = check_exit(c, instance, exit_)
        self.assertEqual((r["status"], r["quality"]), ("partial_checked", "open"))
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            check_exit(c, instance, dict(exit_, frontier=exit_["frontier"][:1]))
        for key, value in [("lower", 2), ("upper", 1)]:
            with self.assertRaisesRegex(Diagnostic, "E_BOUND"):
                check_exit(c, instance, {**exit_, key: value})
        with self.assertRaisesRegex(Diagnostic, "E_CHOICE"):
            check_exit(host(instance, goal), instance, exit_)

    def test_budget_is_not_proof(self):
        c = declare_contract(MODEL, DECIDE, [THREE])
        r = check_exit(c, THREE, OPT, limit=7)
        self.assertEqual((r["status"], r["execution"]), ("unknown", "open"))
        self.assertEqual(check_exit(c, THREE, OPT, limit=8)["conclusion"], "optimal")
        p = declare(dict(load(EX / "two_machines.json"), params={"n": "Nat"},
                         objective=0))
        self.assertIsNone(decision_domain(p.bind(dict(n=10**20)), 100))
