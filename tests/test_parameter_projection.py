"""P5-01. Parameter discovery, exact partitions, provenance and specialization."""
from copy import deepcopy
from fractions import Fraction
from random import Random
from unittest import TestCase
from unittest.mock import patch

from core.analysis.linear import Row
from core.analysis.projection import Problem, project
from core.math import Diagnostic, canonical, load, scalar
from core.program import lower, run
from formal.kernel import ROOT, check_module
from formal.projection import render
from frontends.derive import materialize, verify
from frontends.program_text import parse
from library.schedule_model import Model
from library.threshold import derive, premises, specialize
from tests.test_move_first import EX, HOST, P, TEXT, compile_program, host

SEED = compile_program(TEXT.replace("2 * bound < 3", "1 * bound < 1"))
TARGET = compile_program()
TWO_THIRDS = canonical(Fraction(2, 3))
FOUR_THIRDS = canonical(Fraction(4, 3))


def task(num, den):
    g = load(EX / "analysis/b01.json")["guarantees"][0]
    return host(guarantees=[dict(g, amount={"rat": [num, den]})])


def q(x):
    return scalar("Rat", x, "/test")


def envelope(groups, target):
    branches = {name: tuple(Row.make(str(i), dict(p=a, y=-1), b, dict(index=i))
                            for i, (a, b) in enumerate(rows)) for name, rows in groups.items()}
    return Problem(dict(task="independent"), "p", "y", (), branches, (0, 1), target)


class Projection(TestCase):
    def test_disconnected_sufficient_set_and_ties(self):
        p = envelope(dict(path=[(1, 0), (-1, 1)]), Fraction(1, 4))
        cert = project(p)
        r = cert["result"]
        self.assertEqual(r["parameter"], canonical(Fraction(0)))
        self.assertEqual(r["sufficient"], canonical([[Fraction(0), Fraction(1, 4)],
                                                   [Fraction(3, 4), Fraction(1)]]))
        with patch("core.analysis.projection._partition", side_effect=AssertionError("search")):
            self.assertEqual(project(p, saved=cert), cert)
        bad = deepcopy(cert)
        bad["pieces"][0]["active"]["path"] = 1
        with self.assertRaisesRegex(Diagnostic, "E_BOUND"):
            project(p, saved=bad)
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            project(p, limit=1)

    def test_non_scheduling_projection_with_nonunit_coefficients(self):
        rows = (Row.make("available", dict(p=3, u=-2), 5, dict(rule="input")),
                Row.make("output", dict(u=4, y=-3), -1, dict(rule="output")))
        p = Problem(dict(task="factory"), "p", "y", ("u",), dict(line=rows), (0, 1), Fraction(4))
        r = project(p)["result"]
        line = r["selected"]["line"]
        self.assertEqual((q(line["slope"]), q(line["intercept"])), (2, 3))
        self.assertEqual(r["sufficient"], canonical([[Fraction(0), Fraction(1, 2)]]))
        self.assertEqual(q(line["multipliers"]["available"]), Fraction(2, 3))
        self.assertEqual(q(line["multipliers"]["output"]), Fraction(1, 3))

    def test_exact_against_direct_rational_evaluation(self):
        rng = Random(501)
        for _ in range(36):
            groups = {str(k): [(rng.randint(-4, 4), rng.randint(-3, 6)) for _ in range(3)]
                      for k in range(3)}
            target = Fraction(rng.randrange(1, 10), 3)
            p = envelope(groups, target)
            r = project(p)["result"]
            intervals = [tuple(map(q, pair)) for pair in r["sufficient"]]
            for x in [q(r["parameter"]), *(Fraction(i, 40) for i in range(41))]:
                bound = max(min(a*x+b for a, b in rows) for rows in groups.values())
                self.assertEqual(bound <= target, any(a <= x <= b for a, b in intervals))
                self.assertLessEqual(q(r["minimum"]), bound)
                if x == q(r["parameter"]):
                    self.assertEqual(q(r["minimum"]), bound)


class Threshold(TestCase):
    def test_new_guard_and_lean_transfer_without_scheduling_proposals(self):
        with patch.object(Model, "propose", side_effect=AssertionError("preselected weights")):
            program, cert = derive(SEED, HOST)
            self.assertEqual(program.id, TARGET.id)
            with patch("core.analysis.projection._partition", side_effect=AssertionError("search")), \
                    patch("core.analysis.linear.Branch.propose", side_effect=AssertionError("new branch")):
                report = verify(SEED, HOST, cert)
        self.assertEqual(report["status"], "kernel_derivation_checked")
        self.assertEqual(report["task"], report["proof_task"])
        self.assertEqual(report["program_upper"], FOUR_THIRDS)
        self.assertEqual(report["condition"]["sufficient"], [[TWO_THIRDS, TWO_THIRDS]])
        self.assertEqual(set(report["envelope"]["axioms"]),
                         {"parameterSet", "envelopeFloor", "envelopeWitness", "requestedRatio"})
        self.assertNotIn("sorryAx", str(report["envelope"]["axioms"]))
        self.assertEqual(report["program_proof"]["coverage"], "proved")
        self.assertEqual(report["program_proof"]["domination"], "proved")
        raw = materialize(parse(TEXT)[0], HOST, program)
        self.assertEqual(lower(P, raw).id, program.id)
        instance = P.bind(load(EX / "analysis/bad_order.json"))
        self.assertEqual(run(SEED, HOST, instance)["status"], "counterexample")
        self.assertEqual(run(program, HOST, instance)["exit"]["objective"], 2)
        self.assertEqual(report["tightness"], "open")

    def test_independent_of_initial_value_and_exposes_full_lineage(self):
        for initial in (Fraction(1, 8), Fraction(1, 2), Fraction(7, 10), Fraction(1)):
            program, cert = derive(specialize(SEED, initial), HOST)
            self.assertEqual(program.id, TARGET.id)
            p = cert["projection"]
            self.assertEqual(p["result"]["minimum"], FOUR_THIRDS)
            self.assertEqual(p["result"]["direction"], "sufficient")
            chosen = p["result"]["selected"]
            self.assertEqual(q(chosen["first"]["intercept"]), 1)
            self.assertEqual(q(chosen["small"]["slope"]), Fraction(1, 2))
            self.assertEqual(set(chosen["small"]["multipliers"]), {"small", "left", "right", "work"})
            for tag in ("largeLeft", "largeRight"):
                self.assertEqual(q(chosen[tag]["slope"]), -1)
                self.assertEqual(q(chosen[tag]["intercept"]), 2)
                row = next(r for r in p["input"]["branches"][tag] if r["name"] == "carried")
                self.assertTrue({"permutationOK", "ledgerOK", "monotoneOK", "firstOK"}
                                <= set(row["origin"]["goals"]))
                self.assertTrue(row["origin"]["obligations"])

    def test_changed_goal_and_unsuccessful_path(self):
        weaker = verify(SEED, task(7, 5))
        self.assertEqual(weaker["status"], "kernel_derivation_checked")
        self.assertNotEqual(weaker["task"], weaker["proof_task"])
        self.assertEqual(weaker["condition"]["sufficient"], canonical([[Fraction(3, 5), Fraction(4, 5)]]))
        self.assertEqual(weaker["program_upper"], FOUR_THIRDS)
        stronger = verify(SEED, task(5, 4), local_only=True)
        self.assertEqual(stronger["status"], "blocked")
        self.assertFalse(stronger["candidate_rejected"])
        self.assertEqual(stronger["condition"]["sufficient"], [])
        self.assertIsNone(stronger["candidate"])
        self.assertEqual(stronger["program_theorem"], "open")
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            derive(SEED, HOST, weaker["certificate"])

    def test_withdrawn_sources_and_changed_chooser(self):
        _, saved = derive(SEED, HOST)
        for name in ("permutationOK", "monotoneOK", "workOK", "pathCoverage", "ledgerOK"):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                derive(SEED, HOST, saved, withdrawn=[name])
            result = verify(SEED, HOST, withdrawn=[name], local_only=True)
            self.assertEqual(result["status"], "blocked")
            self.assertEqual(result["program_theorem"], "open")
            self.assertFalse(result["candidate_rejected"])
        local = verify(SEED, HOST, withdrawn=["pathCoverage"], local_only=True)
        self.assertEqual(local["condition"]["minimum"], FOUR_THIRDS)
        lost = premises(SEED, HOST, withdrawn=["permutationOK"])
        self.assertIn("carried", [r["row"] for r in lost.scope["missing"]])
        wrong = compile_program(TEXT.replace("load[machine] == best", "best <= load[machine]"))
        with self.assertRaisesRegex(Diagnostic, "E_PREMISE"):
            derive(wrong, HOST)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            derive(TARGET, HOST, saved)

    def test_invalid_elimination_origin_scope_or_conclusion(self):
        _, saved = derive(SEED, HOST)
        for key, code in (("origin", "E_ORIGIN"), ("weight", "E_COMBINATION"), ("piece", "E_COVERAGE"),
                          ("selected", "E_BOUND"), ("claim", "E_BOUND"), ("target", "E_EVIDENCE")):
            edited = deepcopy(saved)
            p = edited["projection"]
            if key == "origin":
                del p["input"]["branches"]["largeLeft"][-2]["origin"]["goals"]["permutationOK"]
            elif key == "weight":
                p["projections"]["small"]["rounds"][0]["combinations"][0]["origin"]["multipliers"][0] = -1
            elif key == "piece":
                del p["pieces"][0]
            elif key == "selected":
                p["result"]["selected"]["largeLeft"]["slope"] = 0
            elif key == "claim":
                p["result"]["direction"] = "necessary"
            else:
                edited["candidate"] = SEED.id
            with self.subTest(key=key), self.assertRaisesRegex(Diagnostic, code):
                derive(SEED, HOST, edited)

    def test_local_results_do_not_sign_a_family_and_lean_rejects_wrong_minimum(self):
        result = verify(SEED, HOST, local_only=True)
        self.assertEqual(result["program_theorem"], "open")
        with patch("formal.projection.build", side_effect=RuntimeError("offline")):
            missing = verify(SEED, HOST, result["certificate"])
        self.assertEqual(missing["status"], "incomplete")
        self.assertEqual(missing["program_theorem"], "open")
        bad = deepcopy(result["certificate"]["projection"])
        bad["result"]["minimum"] = {"rat": [3, 2]}
        source, names = render(bad)
        status, _, log = check_module(ROOT, source, names)
        self.assertNotEqual(status, "accepted")
        self.assertRegex(log, r"ORPROOF_AXIOMS envelopeFloor .*sorryAx")

    def test_missing_permutation_in_actual_program_does_not_inherit_the_proof(self):
        bad = compile_program(TEXT.replace("j = i - 1", "j = i - 0"))
        result = verify(bad, HOST)
        self.assertEqual(result["condition"]["minimum"], FOUR_THIRDS)
        self.assertEqual(result["status"], "incomplete")
        self.assertEqual(result["program_theorem"], "open")
        self.assertIn("orderOK", result["program_proof"]["kernel"]["diagnostic_goals"])
