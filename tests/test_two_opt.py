"""Movement, full pricing and neighborhood-local guarantees for anchored tours."""
from copy import deepcopy
from itertools import permutations
from random import Random
from unittest import TestCase
from unittest.mock import patch

from core.contracts import check_exit, declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.search.neighborhood import Reversals, scan, verify
from formal.kernel import ROOT, check_module
from formal.reversal import render
from library.two_opt import MOVES, improve, tour_problem
from tests.test_regions import EX, TOUR

START = load(EX / "search/start.json")
LOCAL = load(EX / "search/local.json")
SPEC = load(EX / "search/two_opt.json")


def host(instance=TOUR):
    return declare_contract(instance.problem, SPEC, [instance])


def price(d, route):
    n = len(route)
    return sum(d[n*i+j] for i, j in zip(route, route[1:]+route[:1]))


class TwoOpt(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checked = improve(TOUR, host(), START, pricing="symmetric")
        cls.certificate = cls.checked["certificate"]

    def test_tour_legal_moves_pricing_and_coverage(self):
        r = self.checked
        self.assertEqual(r["status"], "local_checked", r["kernel"].get("log"))
        self.assertEqual(r["costs"], [37, 35, 34])
        self.assertEqual(r["moves"], [[1, 2], [3, 4]])
        self.assertEqual(r["evaluated"], 15)
        self.assertEqual(r["local"], "proved")
        self.assertEqual(r["global_optimality"], "open")
        self.assertEqual(r["exit"]["conclusion"], "feasible")
        self.assertEqual(r["exit"]["goals"][0]["checked"], 5)
        self.assertEqual(r["kernel"]["status"], "kernel_checked")
        self.assertTrue({"localOK", "step2", "sym", "boundaryOK", "retained",
                         "ORProof.Reversal.preservesTour", "ORProof.Reversal.decreases"}
                        <= set(r["kernel"]["axioms"]))
        self.assertNotIn("sorryAx", str(r["kernel"]["axioms"]))
        full = improve(TOUR, host(), START, lean=False)
        self.assertEqual(r["output"], full["output"])
        replayed = improve(TOUR, host(), START, self.certificate, pricing="symmetric", lean=False)
        self.assertEqual(replayed["certificate"], self.certificate)

    def test_local_does_not_imply_global(self):
        r = improve(TOUR, host(), LOCAL)
        self.assertEqual(r["status"], "local_checked", r["kernel"].get("log"))
        self.assertEqual(r["costs"], [35])
        self.assertEqual(r["global_optimality"], "open")
        self.assertLess(self.checked["costs"][-1], r["costs"][0])
        with patch("core.contracts.check.decision_domain", side_effect=AssertionError("enumeration")):
            report = check_exit(host(), TOUR, r["output"], limit=5)
            self.assertEqual(report["goals"][0]["status"], "proved")
            bare = check_exit(host(), TOUR, dict(kind="solution", point=START), limit=5)
            self.assertEqual(bare["status"], "refuted")
            self.assertEqual(bare["goals"][0]["reason"], "improving_neighbor")

    def test_budget_samples_and_zero_moves(self):
        r = improve(TOUR, host(), START, budget=7)
        self.assertEqual(r["status"], "budget_exhausted", r["kernel"].get("log"))
        self.assertEqual(r["costs"], [37, 35])
        self.assertEqual(r["evaluated"], 7)
        self.assertEqual(r["local"], "open")
        self.assertNotIn("localOK", r["kernel"]["axioms"])
        self.assertNotIn("output", r)
        partial = r["certificate"]["rounds"][-1]["scan"]
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            verify(TOUR, r["point"], MOVES, partial)
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            verify(TOUR, r["point"], MOVES, dict(partial, coverage="complete"))
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            check_exit(host(), TOUR, self.checked["output"], limit=4)
        improving = improve(TOUR, host(), START, budget=1, lean=False)
        self.assertEqual(improving["local"], "refuted")
        self.assertEqual(improving["costs"], [37])
        for n in (1, 2, 3):
            instance = tour_problem(n).bind(dict(d=[0]*(n*n)))
            result = improve(instance, host(instance), dict(t=list(range(n))), budget=0, lean=False)
            self.assertEqual(result["status"], "local_checked")
            self.assertEqual(result["evaluated"], 0)

    def test_reject_wrong_center_instance_and_neighborhood(self):
        old = self.checked["output"]
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            check_exit(host(), TOUR, dict(old, point=LOCAL))
        other = deepcopy(SPEC)
        other["guarantees"][0]["neighborhood"]["exclude_full"] = False
        wider = declare_contract(TOUR.problem, other, [TOUR])
        self.assertNotEqual(wider.id, host().id)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            check_exit(wider, TOUR, old)
        hamming = declare_contract(TOUR.problem, dict(SPEC, guarantees=[dict(kind="local", hamming=2)]), [TOUR])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            check_exit(hamming, TOUR, old)
        instance = TOUR.problem.bind(dict(d=[0]*25))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            check_exit(host(instance), instance, old)
        with self.assertRaisesRegex(Diagnostic, "E_FEASIBILITY"):
            improve(TOUR, host(), dict(t=[0, 1, 1, 3, 4]), lean=False)

    def test_missing_last_round_duplicate_action_and_corrupted_delta(self):
        for field in ("drop", "move", "price", "duplicate", "missing"):
            proof = deepcopy(self.certificate)
            first = proof["rounds"][0]
            rows = first["scan"]["rows"]
            if field == "drop":
                proof["rounds"].pop()
            elif field == "move":
                first["chosen"] = [1, 3]
            elif field == "price":
                rows[0]["delta"] -= 2
            elif field == "duplicate":
                rows[0] = rows[1]
            else:
                rows.pop()
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                improve(TOUR, host(), START, proof, pricing="symmetric", lean=False)
        for bad in ([0, 2], [1, 4], [2, 2], [2, 5], [True, 2]):
            with self.assertRaisesRegex(Diagnostic, "E_ACTION"):
                MOVES.apply(START, bad)

    def test_directed_instance_needs_full_cost(self):
        d = list(dict(TOUR.parameters)["d"])
        d[2*5+1] += 20
        directed = TOUR.problem.bind(dict(d=d))
        first = scan(directed, START, MOVES)["rows"][0]
        self.assertEqual(first["delta"], 18)
        with self.assertRaisesRegex(Diagnostic, "E_SYMMETRY"):
            improve(directed, host(directed), START, pricing="symmetric")
        r = improve(directed, host(directed), START)
        self.assertEqual(r["status"], "local_checked", r["kernel"].get("log"))
        self.assertNotIn("boundaryOK", r["kernel"]["axioms"])
        self.assertNotIn("sym", r["kernel"]["axioms"])
        self.assertEqual(price(d, r["point"]["t"]), r["costs"][-1])

    def test_all_centers_and_small_directed_size_variants(self):
        d = list(dict(TOUR.parameters)["d"])
        for order in permutations(range(1, 5)):
            route = [0, *order]
            original = price(d, route)
            cert = scan(TOUR, dict(t=route), MOVES)
            edges = [(a, b) for a in range(5) for b in range(a+2, 5) if (a, b) != (0, 4)]
            self.assertEqual([row["action"] for row in cert["rows"]], [[a+1, b] for a, b in edges])
            for row, (a, b) in zip(cert["rows"], edges):
                neighbor = route[:a+1]+route[b:a:-1]+route[b+1:]
                self.assertTrue(row["feasible"])
                self.assertEqual(row["delta"], price(d, neighbor)-original)
            r = improve(TOUR, host(), dict(t=route), pricing="symmetric", lean=False)
            self.assertEqual(r["local"], "proved")
            self.assertTrue(all(x > y for x, y in zip(r["costs"], r["costs"][1:])))
        rng = Random(404)
        for n in (4, 6, 7):
            instance = tour_problem(n).bind(dict(d=[rng.randrange(10) for _ in range(n*n)]))
            r = improve(instance, host(instance), dict(t=list(range(n))), lean=False)
            self.assertEqual(r["exit"]["goals"][0]["checked"], n*(n-3)//2)

    def test_lean_refuses_unfinished_center_and_false_symmetry(self):
        d = list(dict(TOUR.parameters)["d"])
        source, names = render(d, [START["t"]], [], [37], False, True)
        status, _, log = check_module(ROOT, source, names)
        self.assertNotEqual(status, "accepted")
        self.assertIn("ORPROOF_AXIOMS localOK sorryAx", log)
        d[1] += 1
        source, names = render(d, [START["t"]], [], [38], True, False)
        status, _, log = check_module(ROOT, source, names)
        self.assertNotEqual(status, "accepted")
        self.assertIn("ORPROOF_AXIOMS sym sorryAx", log)

    def test_sample_with_no_improvement_is_not_a_proof(self):
        partial = scan(TOUR, LOCAL, MOVES, [[1, 2]])
        self.assertEqual(verify(TOUR, LOCAL, MOVES, partial, require_complete=False)["local"], "open")
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            check_exit(host(), TOUR, dict(kind="solution", point=LOCAL, certificate=partial))
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            scan(TOUR, LOCAL, MOVES, [[1, 2], [1, 2]])

    def test_generic_reversal_filters_infeasible_neighbors_in_maximization(self):
        p = declare(dict(schema="orproof.problem.v1", params={},
                         decisions=dict(v=dict(type=["Vec", 3, "Int"], domain=[-1, 1])),
                         assumptions=[], constraints=[["<=", ["at", "v", 0], 0]],
                         direction="maximize", objective=["at", "v", 0]))
        instance = p.bind({})
        moves = Reversals("v", 0, False)
        center = {"v": [0, 1, -1]}
        cert = scan(instance, center, moves)
        self.assertFalse(cert["rows"][0]["feasible"])
        self.assertEqual(verify(instance, center, moves, cert)["local"], "proved")
        start = {"v": [-1, 1, 0]}
        r = verify(instance, start, moves, scan(instance, start, moves))
        self.assertEqual([row["action"] for row in r["improving"]], [[0, 2]])
        with self.assertRaisesRegex(Diagnostic, "E_NEIGHBORHOOD"):
            scan(instance, center, MOVES)
