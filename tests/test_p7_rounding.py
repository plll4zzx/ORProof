"""Kernel composition and negative controls for the P7 rounding route."""
from copy import deepcopy
from fractions import Fraction
import json
from unittest import TestCase

from core.math import Diagnostic, canonical, load
from core.program import explore, lower
from formal import vector
from frontends.program_text import parse
from tests.p7.evidence import Mismatch
from tests.p7.lp_pair import proposal
from tests.p7.rounding import (ANALYSIS, COORDINATES, PROBLEM, R, ROUND, SOURCE, TRIANGLE,
                               certify, coordinate_input, prepare, read_proposal, recheck, relaxation, route)
from tests.p7.weighted import threshold_run, MODEL, inputs

SINGLE = dict(weights=[1, 100], edges=[[0, 1]])


class Rounding(TestCase):
    def test_pair_search_binds_original_and_replays_without_solver(self):
        data = load(TRIANGLE)
        original, _, model = relaxation(data)
        pair = dict(proposal(model.lp), original=original.id)
        self.assertEqual((pair["status"], pair["calls"]), ("candidate", 1))
        witness = read_proposal(data, pair)
        report = route(data, witness)
        self.assertEqual(report["solution"]["cost"], {"rat":[9, 2]})
        self.assertEqual(report["proof"]["unit"], 4)
        with self.assertRaisesRegex(Mismatch, "/proposal"):
            read_proposal(SINGLE, pair)
        # A reported success cannot authorize different prices.
        pair["status"] = "proved"
        pair["witness"]["dual"][0] = 100
        with self.assertRaisesRegex(Diagnostic, "E_DUAL"):
            prepare(data, read_proposal(data, pair))

    def test_budget_and_infeasible_pair_do_not_establish_optimality(self):
        original, _, model = relaxation(SINGLE)
        expired = dict(proposal(model.lp, 0), original=original.id)
        self.assertEqual(expired["calls"], 0)
        self.assertEqual(expired["status"], "budget_exhausted")
        self.assertEqual(route(SINGLE, read_proposal(SINGLE, expired))["original_ratio"], "open")
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            proposal(model.lp, -1)
        from core.math.linear import LinearProgram
        impossible = LinearProgram(((1,), (-1,)), (1, 0), (1,), 0)
        self.assertEqual(proposal(impossible)["status"], "no_pair")
        self.assertEqual(proposal(LinearProgram((), (), (), 17))["witness"], dict(primal=[], dual=[]))

    def test_program_composition_and_triangle_exit(self):
        data, witness = load(TRIANGLE), load(R/"triangle.json")
        report = route(data, witness)
        self.assertEqual(report["route"], "round")
        self.assertEqual(report["solution"]["cost"], {"rat":[9, 2]})
        self.assertEqual(report["transfer"]["bound"], {"rat":[9, 4]})
        self.assertEqual(report["coordinates"], dict(n=3, den=2, q=[1, 1, 1]))
        self.assertEqual(report["proof"]["unit"], 4)
        self.assertEqual(report["proof"]["loop_heads"], 4)
        self.assertEqual(report["proof"]["cost_numerator"], 18)
        self.assertEqual(report["execution"]["exit"]["reason"], "enumeration_limit")
        axioms = report["proof"]["axioms"]
        for name in ("checkedVector", "Original.Half.lift", "Original.Half.lpOptimal",
                     "Recover.fractional", "Recover.certified", "Observed.costOK",
                     "Observed.solution", "Observed.allRuns"):
            self.assertIn(name, axioms)
            self.assertLessEqual(set(axioms[name]), {"propext", "Quot.sound", "Classical.choice"})
        saved = json.loads(json.dumps(report))
        self.assertEqual(recheck(data, witness, saved)["proof"]["target"], report["proof"]["target"])
        saved["proof"]["source"] = "unauthorized code"
        with self.assertRaisesRegex(Mismatch, "/proof/source"):
            recheck(data, witness, saved)

    def test_without_optimality_only_fractional_bound_survives(self):
        for w, reason in ((dict(primal=[1, 1]), "missing_dual"),
                          (dict(primal=[1, 1], dual=[1, 0, 0]), "positive_gap")):
            partial = route(SINGLE, w)
            self.assertEqual(partial["obstruction"], reason)
            self.assertEqual(partial["original_ratio"], "open")
            self.assertEqual(partial["cost"], {"rat":[101, 1]})
            self.assertIn("Observed.fractional", partial["proof"]["axioms"])
            self.assertNotIn("Observed.solution", partial["proof"]["axioms"])
            self.assertNotIn("solution", partial)
        only = route(SINGLE, dict(dual=[1, 0, 0]))
        self.assertEqual(only["transfer"]["bound"], {"rat":[1, 1]})
        self.assertEqual(only["original_ratio"], "open")
        self.assertNotIn("proof", only)
        self.assertEqual(route(SINGLE)["obstruction"], "missing_witness")

    def test_fallback_has_its_own_original_certificate(self):
        result = route(SINGLE, dict(primal=[1, 1]), fallback=True)
        self.assertEqual(result["route"], "primal_dual")
        self.assertEqual(result["rounding_ratio"], "open")
        self.assertEqual(result["original_ratio"], "proved")
        self.assertEqual(result["point"], {"x":[1, 1]})
        self.assertEqual(result["solution"]["point"], {"x":[1, 0]})
        self.assertEqual(result["solution"]["cost"], {"rat":[1, 1]})
        self.assertEqual(result["fallback"]["proof"]["program_theorem"], "proved")
        self.assertIn("checkedOriginal", result["fallback"]["certificate"]["axioms"])

    def test_zero_weights_and_empty_graph(self):
        for data, witness in ((dict(weights=[], edges=[]), dict(primal=[], dual=[])),
                              (dict(weights=[0, 0], edges=[[0, 1]]),
                               dict(primal=canonical([Fraction(1, 3), Fraction(2, 3)]), dual=[0, 0, 0]))):
            r = route(data, witness)
            self.assertEqual(r["original_ratio"], "proved")
            self.assertEqual(r["solution"]["cost"], {"rat":[0, 1]})
            self.assertIn("Observed.allRuns", r["proof"]["axioms"])

    def test_remove_nonzero_upper_price_and_recheck(self):
        data = dict(weights=[1, 2], edges=[[0, 1]])
        report = route(data, dict(primal=[1, 0], dual=[2, 1, 0]))
        self.assertEqual(report["edge_prices"], [{"rat":[1, 1]}])
        self.assertEqual(report["normalized"]["bound"], report["transfer"]["bound"])
        self.assertEqual(report["solution"]["point"]["x"], [1, 0])

    def test_bad_lp_and_changed_graph(self):
        for witness, code in ((dict(primal=[0, 0]), "E_PRIMAL"),
                              (dict(primal=[2, 0]), "E_PRIMAL"),
                              (dict(primal=[1, 0], dual=[2, 0, 0]), "E_DUAL"),
                              (dict(primal=[True, 1]), "E_TYPE"),
                              (dict(dual=[1]), "E_DIMENSION"),
                              (dict(primal=[1, 0], status="proved"), "E_WITNESS")):
            with self.assertRaisesRegex(Diagnostic, code):
                prepare(SINGLE, witness)
        changed = deepcopy(SINGLE)
        changed["edges"] = [[1, 0]]
        with self.assertRaisesRegex(Diagnostic, "E_ASSUMPTION"):
            prepare(changed, dict(primal=[1, 0]))

    def test_threshold_or_observed_answer_cannot_be_substituted(self):
        bad = lower(PROBLEM, parse(SOURCE.replace("den <= 2", "den < 2"))[0])
        graph, _ = vector.generate(ROUND, ANALYSIS, [COORDINATES])
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            vector.verify(bad, ANALYSIS, [COORDINATES], graph)
        self.assertEqual(vector.verify(bad, ANALYSIS, [COORDINATES])["program_theorem"], "open")
        with self.assertRaisesRegex(Mismatch, "/lean"):
            certify(SINGLE, dict(x=[0, 1]), dict(q=[1, 0], n=2, den=1), [Fraction(1)])

    def test_all_orders_match_specialized_threshold_program(self):
        for q in ([], [0], [1, 0], [2, 1, 0], [0, 1, 2, 1]):
            primal = [Fraction(v, 2) for v in q]
            instance = PROBLEM.bind(coordinate_input(primal))
            runs = explore(ROUND, ANALYSIS, instance)
            self.assertEqual(runs["coverage"], "complete")
            old = MODEL.bind(dict(inputs(len(q), []), w=[1]*len(q)))
            point = threshold_run(old, primal)["output"]["point"]
            for trace in runs["executions"]:
                self.assertEqual(trace["output"]["point"], point)
                self.assertEqual(sorted(trace["actions"]), list(range(len(q))))
