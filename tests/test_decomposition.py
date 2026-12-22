"""Check the master against direct enumeration and submit damaged certificates to Lean."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from random import Random
from unittest import TestCase
from unittest.mock import patch

from core.analysis.decomposition import SCHEMA, inequality, reconstruct, solve
from core.math import Diagnostic, identity
from formal import decomposition, kernel
from frontends import decomposition as cli
from library import flow
from tests.test_scopes import example, rat


def interchangeable(n):
    sites = {f"store{i:02}": dict(capacity=1, fixed=3) for i in range(n)}
    jobs = {"orders": dict(demand=n//2, cost=dict.fromkeys(sites, 2))}
    return dict(schema=SCHEMA, model=dict(kind="decomposition", master=sites, subproblems=jobs,
                                        coupling="shared_capacity", direction="minimize", bound="lower"))


def small_cases(count):
    rng = Random(257)
    for _ in range(count):
        def cost():
            return rat(rng.randint(-4, 7), rng.choice([1, -2, 3]))
        master = {f"f{i}": dict(capacity=rng.randrange(5), fixed=cost()) for i in range(rng.randint(1, 3))}
        parts = {f"j{j}": dict(demand=rng.randrange(3), cost={i: cost() for i in master})
                 for j in range(rng.randint(1, 3))}
        yield dict(schema=SCHEMA, model=dict(kind="decomposition", master=master, subproblems=parts,
                                            coupling="shared_capacity", direction="minimize", bound="lower"))


def number(v):
    return Fraction(v) if type(v) is int else Fraction(*v["rat"])


def assignments(s):
    # Enumerate every unit's destination and every binary master directly.
    sites = s["model"]["master"]
    parts = s["model"]["subproblems"]
    units = [j for j in parts for _ in range(parts[j]["demand"])]
    shipments = []
    for chosen in product(sites, repeat=len(units)):
        load = {i: chosen.count(i) for i in sites}
        if all(load[i] <= sites[i]["capacity"] for i in sites):
            shipments.append((set(chosen), sum(number(parts[j]["cost"][i]) for j,i in zip(units,chosen))))
    for bits in product([False, True], repeat=len(sites)):
        opened = dict(zip(sites,bits))
        active = {i for i in sites if opened[i]}
        fixed = sum(number(sites[i]["fixed"]) for i in active)
        for used, cost in shipments:
            if used <= active:
                yield opened, fixed+cost


def verify(s, c=None):
    a = solve(s, c)
    proof = decomposition.certify(json.dumps(s), json.dumps(c) if c is not None else None, a)
    return a[0], proof


class CutChecks(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.Benders").check_returncode()

    def reject_in_kernel(self, s, a, name, c=None):
        code, names = decomposition.render(json.dumps(s), json.dumps(c) if c is not None else None, a)
        status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
        self.assertNotEqual(status, "accepted", log[:400])
        self.assertIn("sorryAx", axioms[name], log[:400])

    def test_signed_small_instances_and_each_cut_against_every_assignment(self):
        count = feasible = 0
        for s in small_cases(500):
            rows = solve(s)
            with patch("library.flow.solve", side_effect=AssertionError):
                m = reconstruct(s, None, rows)
            a = rows[0]
            best = None
            for opened, cost in assignments(s):
                count += 1
                best = cost if best is None else min(cost, best)
                for cut in a["cuts"]:
                    self.assertLessEqual(inequality(m, cut).lower(opened), cost*m.scale)
            if best is None:
                self.assertIsNone(a["value"])
            else:
                feasible += 1
                self.assertEqual(Fraction(*a["value"]), best)
        self.assertEqual((feasible, count), (383, 4961))

    def test_feasibility_and_cost_leaves(self):
        s, c = example("facility")
        a, p = verify(s, c)
        self.assertEqual((a["value"], p["candidate_claim"]), ([10, 1], "feasible"))
        self.assertEqual(a["cover"], ["capacity", ["capacity", 0]])
        self.assertTrue({"allOpenings", "allOrigins", "exhaustive", "primal", "submittedFeasible",
                         "globalOptimum"} <= p["axioms"].keys())
        self.assertEqual(p["pricing_completeness"], "open")
        bad = dict(a, cover=["capacity", ["capacity", "capacity"]])
        with self.assertRaisesRegex(Diagnostic, "E_CUT"):
            reconstruct(s, c, [bad])
        self.reject_in_kernel(s, bad, "exhaustive")
        # No completion may be dropped from the root region.
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            reconstruct(s, c, [dict(a, cover=a["cover"][:1])])
        self.reject_in_kernel(s, dict(a, cover=a["cover"][1]), "exhaustive")

    def test_transfer_of_tight_cut_and_nonoptimal_submission(self):
        s, c = example("depots")
        a, p = verify(s, c)
        self.assertEqual((p["candidate_value"], a["value"]), ([30, 1], [15, 1]))
        self.assertEqual(dict(a["plan"]["opened"]), dict(central=True, local=True, spare=False))
        k = a["cover"][1][1]
        self.assertEqual(k, a["cover"][0][1])
        self.assertNotEqual(a["cuts"][k]["origin"]["opened"], a["plan"]["opened"])
        m = reconstruct(s, c, [a])
        cut = inequality(m, a["cuts"][k])
        self.assertEqual((cut.constant, cut.coefficients), (14, dict(central=-6, local=7, spare=10)))
        self.assertEqual(cut.lower(dict(central=True, local=True)), 15)
        # This inequality at the root is weaker than at the optimal opening.
        with self.assertRaisesRegex(Diagnostic, "E_BOUND"):
            reconstruct(s, c, [dict(a, cover=k)])
        self.reject_in_kernel(s, dict(a, cover=k), "exhaustive")

    def test_missing_incomplete_or_overbooked_recovery(self):
        s, c = example("facility")
        a = solve(s)[0]
        for case, code in (("missing", "E_COVERAGE"), ("timeout", "E_OPEN"), ("shared", "E_COUPLING")):
            wrong, candidate = deepcopy(a), deepcopy(c)
            r = wrong["plan"]["parts"]
            if case == "missing":
                r.pop()
                del candidate["parts"]["B"]
            elif case == "timeout":
                r[1]["status"] = candidate["parts"]["B"]["status"] = "timeout"
            else:
                r[1]["flow"] = [["east", 2], ["west", 0]]
                candidate["parts"]["B"]["flow"] = dict(r[1]["flow"])
                wrong["value"] = [12, 1]
                candidate["value"] = 12
            with self.assertRaisesRegex(Diagnostic, code):
                reconstruct(s, None, [wrong])
            with self.assertRaises(Diagnostic):
                solve(s, candidate)
            self.reject_in_kernel(s, wrong, "primal")
            self.reject_in_kernel(s, a, "submittedFeasible", candidate)

    def test_dual_sign_lane_mapping_and_origin_tightness(self):
        s, _ = example("depots")
        a = solve(s)[0]
        for kind in ("negative", "overpriced", "reordered", "slack", "lost"):
            wrong = deepcopy(a)
            dual = wrong["cuts"][1]
            if kind == "negative":
                dual["capacityPrice"][0][1] = -1
            elif kind == "overpriced":
                dual["demandPrice"][0][1] += 1
            elif kind == "reordered":
                dual["capacityPrice"].reverse()
            elif kind == "slack":
                dual["capacityPrice"][-1][1] += 1
            else:
                dual["origin"]["parts"].pop()
            with self.assertRaises(Diagnostic):
                reconstruct(s, None, [wrong])
            self.reject_in_kernel(s, wrong, "checkedCuts")

    def test_fractional_negative_cost_and_changed_fixed_charge(self):
        s, c = example("facility")
        s["model"]["subproblems"]["A"]["cost"]["east"] = rat(3, -2)
        s["model"]["master"]["west"]["fixed"] = rat(-1, 3)
        c["value"] = rat(8, 3)
        a, _ = verify(s, c)
        self.assertEqual((a["scale"], a["value"]), (6, [8, 3]))
        s["model"]["master"]["east"]["fixed"] = 0
        self.reject_in_kernel(s, a, "primal")
        self.reject_in_kernel(s, a, "submittedFeasible", c)
        with self.assertRaisesRegex(Diagnostic, "E_RECOVERY"):
            reconstruct(s, None, [a])

    def test_infeasibility_is_not_a_cost(self):
        s, _ = example("facility")
        s["model"]["master"]["west"]["capacity"] = 0
        a, p = verify(s)
        self.assertEqual((p["conclusion"], a["plan"], a["value"]), ("infeasible", None, None))
        self.assertNotIn("globalOptimum", p["axioms"])
        s["model"]["master"]["west"]["capacity"] = 1
        self.reject_in_kernel(s, a, "noAssignment")
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            reconstruct(s, None, [a])
        self.assertEqual(verify(s)[0]["value"], [11, 1])

    def test_one_tight_cut_closes_all_openings(self):
        s = interchangeable(24)
        with patch.object(flow, "solve", wraps=flow.solve) as calls:
            a, _ = verify(s)
        self.assertEqual((calls.call_count, a["value"], a["cover"]), (1, [60, 1], 1))
        m = reconstruct(s, None, [a])
        self.assertEqual(inequality(m, a["cuts"][0]).lower({}), 24)
        self.assertEqual(inequality(m, a["cuts"][1]).lower({}), 60)

    def test_zero_demand_and_opening_credit(self):
        s, _ = example("facility")
        for row in s["model"]["subproblems"].values():
            row["demand"] = 0
        s["model"]["master"]["west"].update(capacity=0, fixed=-1)
        a, _ = verify(s)
        self.assertEqual((a["value"], dict(a["plan"]["opened"])), ([-1, 1], dict(east=False, west=True)))

    def test_replay_never_calls_the_subproblem_solver(self):
        s, c = example("facility")
        raw, source = json.dumps(s), json.dumps(c)
        with patch.object(cli.freeze, "verify", return_value=dict(status="unchanged")):
            report, digest = cli.review(raw, source, "pin")
            with patch("library.flow.solve", side_effect=AssertionError):
                self.assertEqual(cli.review(raw, source, "pin", saved=report, expected=digest), (report, digest))
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    cli.review(raw, source+" ", "pin", saved=report, expected=digest)
                report["answers"][0]["cover"] = 0
                with self.assertRaisesRegex(Diagnostic, "E_BOUND"):
                    cli.review(raw, source, "pin", saved=report, expected=identity(cli.SCHEMA, report))
