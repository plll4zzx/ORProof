"""P4-06. Untrusted backend observations, numeric recovery and strict evidence."""
from copy import deepcopy
from fractions import Fraction
from importlib.util import find_spec
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.backends import RAW, audit, replay, scope, solve
from core.contracts import check_exit
from core.math import Diagnostic, canonical, load
from core.problem import declare
from core.problem.domain import decision_domain
from core.search.relaxation import derive
from formal.backend import verify
from formal.kernel import ROOT, check_module
from tests.test_regions import EX, JOBS, PACK, IMPOSSIBLE, contract
from tests.test_relaxation import COVER, shifted, rat

FILES = EX / "backend"
FLOW = declare(load(FILES / "flow.json")).bind(load(FILES / "network.json"))
FLOAT = load(FILES / "fractional.json")


def observation(instance, values, **kwargs):
    response = dict(schema=RAW, scope=scope(derive(instance), "cost"),
                    backend=dict(name="specimen", version="1"), status="optimal",
                    precision="exact", tolerance=0, scale=1, values=values, objective=None,
                    bound=None, dual=None, details={})
    return dict(response, **kwargs)


class Recovery(TestCase):
    def test_float_observation_has_no_bound_or_solver_authority(self):
        report = audit(FLOW, FLOAT)
        self.assertEqual(report["conclusion"], "feasible")
        self.assertEqual(report["point"], dict(f=[3, 1, 2, 1, 3]))
        self.assertEqual(report["bounds"], dict(lower=None, upper=16))
        r = report["recovery"]
        self.assertTrue(r["rounded"])
        self.assertEqual(r["before"]["maximum"], canonical(3-Fraction.from_float(2.9999999)))
        self.assertEqual(r["after"]["maximum"], 0)
        self.assertEqual(r["constraints"], [True]*9)
        self.assertEqual(report["certificate"]["response"], FLOAT)
        proof = verify(FLOW, report["certificate"])
        self.assertEqual(proof["status"], "kernel_evidence_checked", proof.get("log"))
        self.assertEqual(set(proof["axioms"]), {"recoveryOK", "recoveredFeasible"})
        self.assertIsNone(report["proof"])

    def test_rounding_can_break_an_exactly_satisfied_row(self):
        instance = shifted("x", "<=", ["*", 1000000, "x"], 999999)
        raw = observation(instance, [rat(2999999, 1000000)], tolerance=rat(1, 1000000), bound=99)
        report = audit(instance, raw)
        r = report["recovery"]
        self.assertEqual(r["before"]["maximum"], 0)
        self.assertEqual(r["after"]["maximum"], 1)
        self.assertEqual(r["candidate"], dict(x=1))
        self.assertEqual(r["status"], "rejected")
        self.assertEqual(report["conclusion"], "unknown")
        self.assertIsNone(report["point"])
        self.assertIsNone(report["objective"])
        self.assertEqual(verify(instance, report["certificate"])["status"], "unknown")

    def test_interval_must_fit_one_integer_in_original_units(self):
        p = shifted("x", "<", "x", 2)
        raw = observation(p, [[rat(299, 200), rat(301, 200)]],
                          precision="interval", scale=2, tolerance=rat(1, 100))
        ok = audit(p, raw)
        self.assertEqual(ok["point"], dict(x=1))
        self.assertEqual(ok["bounds"], dict(lower=1, upper=None))
        for interval in ([rat(299, 200), rat(302, 200)], [1, 2], [rat(5, 4)]*2):
            result = audit(p, dict(raw, values=[interval]))
            self.assertEqual(result["conclusion"], "unknown")
            self.assertNotIn("candidate", result["recovery"])
        strict = audit(p, dict(raw, values=[[2, 2]]))["recovery"]
        self.assertEqual(strict["status"], "rejected")
        self.assertEqual(strict["before"]["maximum"], 0)
        self.assertFalse(strict["before"]["rows"][0]["holds"])

    def test_observation_and_snapshot_are_pinned_but_replayed(self):
        result = audit(FLOW, FLOAT)
        cert = result["certificate"]
        with patch("core.backends.discrete._run", side_effect=AssertionError("called backend")):
            self.assertEqual(replay(FLOW, cert), result)
        for instance, unit in ((PACK, "cost"), (FLOW, "minutes")):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                replay(instance, cert, unit=unit)
        edited = deepcopy(cert)
        edited["response"]["details"] = {}
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay(FLOW, edited)
        fake = audit(FLOW, dict(FLOAT, status="optimal", bound="900", objective="-1"))
        self.assertEqual(fake["bounds"], dict(lower=None, upper=16))

    def test_invalid_encoding_and_invalid_dual_do_not_create_facts(self):
        for key, value, code in (("scope", {}, "E_SCOPE"), ("precision", "approx", "E_PRECISION"),
                                 ("scale", -1, "E_RANGE"), ("tolerance", rat(1, 2), "E_RANGE"),
                                 ("values", [1], "E_DIMENSION"), ("values", ["1e999"]*5, "E_FLOAT"),
                                 ("objective", "NaN", "E_FLOAT"), ("bound", "inf", "E_FLOAT")):
            with self.subTest(key=key), self.assertRaisesRegex(Diagnostic, code):
                audit(FLOW, dict(FLOAT, **{key: value}))
        with self.assertRaisesRegex(Diagnostic, "E_INTERVAL"):
            audit(COVER, observation(COVER, [[1, 0], [1, 1]], precision="interval"))
        bad = audit(FLOW, dict(FLOAT, dual=[-1]*18))
        self.assertEqual(bad["dual"]["status"], "rejected")
        self.assertEqual(bad["conclusion"], "feasible")
        self.assertIsNone(bad["proof"])

    def test_timeout_does_not_destroy_a_valid_bound(self):
        raw = observation(COVER, None, status="timeout", dual=[rat(1, 3), rat(1, 3), 0, 0])
        result = audit(COVER, raw)
        self.assertEqual(result["bounds"], dict(lower=1, upper=None))
        self.assertEqual(result["conclusion"], "bound")
        self.assertIsNone(result["point"])
        self.assertEqual(result["certificate"]["response"]["status"], "timeout")
        with patch("formal.backend.build", side_effect=RuntimeError("offline")):
            self.assertEqual(verify(COVER, result["certificate"])["status"], "unknown")

    def test_missing_backend_and_unsupported_program(self):
        with patch.dict("sys.modules", {"z3": None}):
            raw = solve(PACK)
        self.assertEqual(raw["status"], "unavailable")
        self.assertEqual(audit(PACK, raw)["conclusion"], "unknown")
        with self.assertRaisesRegex(Diagnostic, "E_AFFINE"):
            solve(JOBS)
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            solve(PACK, timeout_ms=-1)

    def test_preflight_precedes_column_and_matrix_expansion(self):
        p = declare(dict(schema="orproof.problem.v1", params=dict(n="Nat"),
                         decisions=dict(x=dict(type=["Vec", "n", "Nat"], domain=[0, 1])),
                         assumptions=[], constraints=[], direction="minimize", objective=1)).bind(dict(n=10**9))
        with patch("core.backends.model.derive", side_effect=AssertionError("matrix allocation")):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                solve(p)


@skipUnless(find_spec("z3"), "optional requirements-backend.txt")
class Solver(TestCase):
    def test_real_flow_and_contract_with_independent_dual(self):
        raw = solve(FLOW)
        self.assertEqual(raw["status"], "sat", raw)
        self.assertEqual(raw["details"]["calls"], 2)
        self.assertEqual(raw["details"]["size"]["rows"], 18)
        self.assertEqual(raw["details"]["nonzeros"], 30)
        result = audit(FLOW, raw)
        self.assertEqual(result["bounds"], dict(lower=16, upper=16))
        self.assertEqual(result["point"], dict(f=[3, 1, 2, 1, 3]))
        self.assertEqual(result["objective"], 16)
        proof = verify(FLOW, result["certificate"])
        self.assertEqual(proof["status"], "kernel_evidence_checked", proof.get("log"))
        self.assertTrue({"checkedNode", "recoveredOptimal", "mapOK", "recoveryOK"} <= set(proof["axioms"]))
        self.assertNotIn("sorryAx", str(proof["axioms"]))
        out = dict(kind="solution", certificate=result["proof"], point=result["point"])
        with patch("core.contracts.check.decision_domain", side_effect=AssertionError("enumeration")):
            self.assertEqual(check_exit(contract(FLOW), FLOW, out, limit=1)["conclusion"], "optimal")
        bad = proof["target_source"].replace("normalized recovered = (16 : Int)",
                                             "normalized recovered = (15 : Int)")
        self.assertNotEqual(bad, proof["target_source"])
        status, _, _ = check_module(ROOT, bad, proof["declarations"])
        self.assertNotEqual(status, "accepted")

    def test_shifted_rational_cost_negative_maximum_and_two_directions(self):
        rational = shifted(["+", ["*", rat(1, 2), "x"], rat(-3, 2)], "<", "x", 2)
        for p in (rational, COVER, FLOW, PACK):
            _, points = decision_domain(p, 4000)
            better = min if p.problem.direction == "minimize" else max
            optimum = better(r.objective for r in map(p.evaluate, points) if r.feasible)
            result = audit(p, solve(p))
            self.assertEqual(result["conclusion"], "optimal")
            self.assertEqual(result["objective"], canonical(optimum))
        alone = audit(PACK, solve(PACK, dual=False))
        self.assertEqual(alone["bounds"], dict(lower=15, upper=None))
        self.assertEqual(alone["conclusion"], "feasible")

    def test_budget_and_unsat_are_only_observations(self):
        for p, ms, expected, calls in ((IMPOSSIBLE, 10000, "unsat", 1), (PACK, 0, "budget_exhausted", 0)):
            raw = solve(p, timeout_ms=ms)
            self.assertEqual(raw["status"], expected)
            self.assertEqual(raw["details"]["calls"], calls)
            self.assertEqual(audit(p, raw)["conclusion"], "unknown")

    def test_zero_dimensional_constant(self):
        p = declare(dict(schema="orproof.problem.v1", params={}, decisions={}, assumptions=[],
                         constraints=[], direction="minimize", objective=-3)).bind({})
        report = audit(p, solve(p))
        self.assertEqual(report["point"], {})
        self.assertEqual(report["bounds"], dict(lower=-3, upper=-3))
        proof = verify(p, report["certificate"])
        self.assertEqual(proof["status"], "kernel_evidence_checked", proof.get("log"))
