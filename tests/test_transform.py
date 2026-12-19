"""P4-05. Directional transfer, scope, loss composition and original exit replay."""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction
from random import Random
from unittest import TestCase
from unittest.mock import patch

from core.contracts import check_exit
from core.math import Diagnostic, load
from core.problem import declare
from core.search.proofs import bundle
from core.search.relaxation import derive
from core.transforms import Affine, Chain, bind, lift, replay, verify
from formal.kernel import ROOT, check_module
from formal.transform import render, verify as kernel
from tests.test_regions import EX, PACK, IMPOSSIBLE, contract

FILES = EX / "transform"
SOURCE = declare(load(FILES / "problem.json")).bind(load(FILES / "data.json"))
PLAN = load(FILES / "chain.json")
END = load(FILES / "optimal.json")
APPROX = load(FILES / "approximate.json")
EMPTY = dict(bound=None, point=None, loss=None, infeasible=False)


def same(spec):
    ref = dict(problem="source", unit="cost", box=None)
    cost = dict(scale=1, offset=0)
    t = dict(source=ref, target=ref, requires=[], relation=True,
             input_map={k: "src_"+k for k in spec["params"]},
             forward=dict(map={k: "src_"+k for k in spec["decisions"]}, cost=cost),
             recovery=dict(map={k: "dst_"+k for k in spec["decisions"]}, cost=cost))
    return dict(schema=PLAN["schema"], problems={}, links=[t])


class Transform(TestCase):
    def test_forward_parameters_reverse_recovery_and_original_contract(self):
        chain = bind(SOURCE, PLAN)
        self.assertEqual([dict(ep.instance.parameters) for ep in chain.endpoints],
                         [dict(base=4), dict(u=3), dict(v=2)])
        self.assertEqual(Chain(chain.links[:1]).compose(Chain(chain.links[1:])), chain)
        self.assertEqual(chain.combined("recovery"), Affine(6, 13))
        self.assertEqual(len(chain.obligations("optimal")), 4)
        record = verify(SOURCE, PLAN, END, goal="optimal")
        r = record["result"]
        self.assertEqual(r["bounds"], dict(lower=43, upper=43))
        self.assertEqual(r["point"], dict(x=1))
        self.assertEqual([p["objective"] for p in r["path"]], [20, 43])
        self.assertNotIn("equivalent", r["conclusions"])
        out = dict(kind="solution", certificate=record["certificate"], point=r["point"])
        with patch("core.contracts.check.decision_domain", side_effect=AssertionError("second solver")):
            report = check_exit(contract(SOURCE), SOURCE, out)
        self.assertEqual(report["coverage"], "transform_chain")
        self.assertEqual(report["certificate"], record["certificate_id"])
        self.assertEqual(report["conclusion"], "optimal")
        with self.assertRaisesRegex(Diagnostic, "E_EXIT"):
            check_exit(contract(SOURCE), SOURCE, dict(out, point=dict(x=2)))
        proof = kernel(SOURCE, PLAN, END, goal="optimal")
        self.assertEqual(proof["status"], "kernel_transform_checked", proof.get("log"))
        self.assertTrue({"sourceOptimal", "pushChain", "pullChain", "terminalBound", "sourceBound",
                         "inputs0", "inputs1", "recovered"} <= set(proof["axioms"]))
        self.assertNotIn("sorryAx", str(proof["axioms"]))

    def test_affine_loss_keeps_both_offsets(self):
        r = lift(bind(SOURCE, PLAN), APPROX, goal="loss")
        self.assertEqual(r["bounds"], dict(lower=43, upper=49))
        self.assertEqual(r["normalized_loss"], {"scale": {"rat": [6, 5]}, "offset": {"rat": [-13, 5]}})
        self.assertNotIn("optimal", r["conclusions"])
        bad = dict(APPROX, loss=dict(scale=1, offset=0))
        with self.assertRaisesRegex(Diagnostic, "E_LOSS"):
            lift(bind(SOURCE, PLAN), bad)
        proof = kernel(SOURCE, PLAN, APPROX, goal="loss")
        self.assertEqual(proof["status"], "kernel_transform_checked", proof.get("log"))
        self.assertTrue({"targetLoss", "sourceLoss", "lossRule"} <= set(proof["axioms"]))
        self.assertNotIn("sourceOptimal", proof["axioms"])
        rng = Random(405)
        for _ in range(120):
            a, c = [Fraction(rng.randrange(6), rng.randrange(1, 7)) for _ in range(2)]
            b, d, x = [rng.randrange(-10, 10) for _ in range(3)]
            self.assertEqual(Affine(a, b).after(Affine(c, d))(x), a*(c*x+d)+b)

    def test_only_one_way_no_equivalence_or_invented_point(self):
        plan = deepcopy(PLAN)
        plan["links"][0]["recovery"] = None
        plan["links"][0]["forward"]["map"] = None
        c = bind(SOURCE, plan)
        r = lift(c, END, goal="lower")
        self.assertEqual(r["bounds"], dict(lower=43, upper=None))
        self.assertEqual(r["conclusions"], ["lower"])
        self.assertIsNone(r["point"])
        self.assertEqual(len(r["links"][0]["witnesses"]), 3)
        for goal in ("upper", "feasible", "equivalent", "loss", "optimal"):
            with self.assertRaisesRegex(Diagnostic, "E_TRANSFER"):
                c.obligations(goal)
        proof = kernel(SOURCE, plan, END, goal="lower")
        self.assertEqual(proof["status"], "kernel_transform_checked", proof.get("log"))
        self.assertNotIn("pullChain", proof["axioms"])
        self.assertNotIn("recovered", proof["axioms"])
        plan["links"][0]["relation"] = False
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            lift(bind(SOURCE, plan), END)

    def test_restriction_only_and_no_false_empty(self):
        plan = deepcopy(PLAN)
        plan["links"][1]["forward"] = None
        chain = bind(SOURCE, plan)
        r = lift(chain, END, goal="feasible")
        self.assertEqual(r["bounds"], dict(lower=None, upper=43))
        self.assertNotIn("optimal", r["conclusions"])
        for goal in ("lower", "optimal", "equivalent", "infeasible"):
            with self.assertRaisesRegex(Diagnostic, "E_TRANSFER"):
                chain.obligations(goal)
        with self.assertRaisesRegex(Diagnostic, "E_BOUND"):
            lift(chain, dict(EMPTY, infeasible=True))

    def test_scope_and_applicability(self):
        c = bind(SOURCE, PLAN)
        a, b = c.links
        alt = SOURCE.problem.bind(dict(base=5))
        other = bind(alt, PLAN).links[1].source.instance
        for changed in (replace(b.source, instance=other), replace(b.source, unit="wrong"),
                        replace(b.source, box=((1, 3),)),
                        replace(b.source, instance=replace(other, problem=replace(other.problem, direction="maximize")))):
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                Chain((a, replace(b, source=changed)))
        for key, value, code in (("box", [[2, 4]], "E_SCOPE"), ("unit", "other", "E_SCOPE"),
                                 ("problem", "simple", "E_CHAIN")):
            plan = deepcopy(PLAN)
            plan["links"][1]["source"][key] = value
            with self.assertRaisesRegex(Diagnostic, code):
                bind(SOURCE, plan)
        with self.assertRaisesRegex(Diagnostic, "E_PRECONDITION"):
            bind(SOURCE.problem.bind(dict(base=1)), PLAN)
        plan = deepcopy(PLAN)
        plan["links"][0]["source"]["box"] = [[1, 2]]
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            bind(SOURCE, plan)
        plan["links"][0]["recovery"] = None
        self.assertEqual(lift(bind(SOURCE, plan, box=[[1, 2]]), END)["bounds"]["lower"], 43)

    def test_reject_invalid_maps_bounds_and_relations(self):
        for key, bad, code in (("relation", False, "E_RELATION"),
                               ("input_map", {"u": "src_base"}, "E_COST"),
                               ("input_map", {"u": "src_x"}, "E_UNBOUND"),
                               ("input_map", {"u": True}, "E_TYPE"),
                               ("recovery", {"map": None, "cost": {"scale": 1, "offset": 0}}, "E_TYPE")):
            plan = deepcopy(PLAN)
            plan["links"][0][key] = bad
            with self.subTest(key=key), self.assertRaisesRegex(Diagnostic, code):
                lift(bind(SOURCE, plan), END)
        for rule, key, bad, code in (("forward", "scale", -1, "E_SIGN"),
                                     ("forward", "offset", 4, "E_COST"),
                                     ("recovery", "offset", 0, "E_COST")):
            plan = deepcopy(PLAN)
            plan["links"][0][rule]["cost"][key] = bad
            with self.assertRaisesRegex(Diagnostic, code):
                lift(bind(SOURCE, plan), END)
        for evidence, code in ((dict(END, bound=6), "E_BOUND"), (dict(END, point={"z": 2}), "E_FEASIBILITY"),
                               (dict(END, infeasible=True), "E_CONFLICT")):
            with self.assertRaisesRegex(Diagnostic, code):
                lift(bind(SOURCE, PLAN), evidence)

    def test_replay_pins_all_data_and_kernel_rejects_wrong_composition(self):
        report = verify(SOURCE, PLAN, END, goal="optimal")
        cert = report["certificate"]
        self.assertEqual(replay(SOURCE, cert, goal="optimal"), report)
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay(SOURCE.problem.bind(dict(base=5)), cert, goal="optimal")
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay(SOURCE, dict(cert, evidence=APPROX), goal="optimal")
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay(SOURCE, cert, goal="lower")
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            replay(SOURCE, cert, goal="optimal", limit=5)
        src, names, _ = render(bind(SOURCE, PLAN), report["result"])
        old = "+ (13 : Int)"
        self.assertIn(old, src)
        first, rest = src.split("theorem pullChain", 1)
        bad = first + "theorem pullChain" + rest.replace(old, "+ (0 : Int)", 1)
        status, _, log = check_module(ROOT, bad, names)
        self.assertNotEqual(status, "accepted")
        self.assertRegex(log, r"ORPROOF_AXIOMS pullChain .*sorryAx")

    def test_changed_sense_and_fractional_cost(self):
        plan = deepcopy(PLAN)
        problem = plan["problems"]["simple"]
        problem.update(direction="maximize", objective=["-", 0, ["*", 2, problem["objective"]]])
        for rule in ("forward", "recovery"):
            plan["links"][1][rule]["cost"]["scale"] = {"rat": [3, 2]}
        target = dict(APPROX, bound=-10)
        chain = bind(SOURCE, plan)
        self.assertEqual(chain.plan("loss")["target_requirements"], ["upper", "point", "loss"])
        self.assertEqual(chain.plan("lower")["target_requirements"], ["upper"])
        self.assertEqual(chain.plan("optimal")["source_checks"], ["bounds_meet"])
        result = lift(bind(SOURCE, plan), target, goal="loss")
        self.assertEqual(result["bounds"], dict(lower=43, upper=49))
        self.assertEqual(result["objective"], 49)
        self.assertEqual(result["recovery_bound"], 49)
        proof = kernel(SOURCE, plan, target, goal="loss")
        self.assertEqual(proof["status"], "kernel_transform_checked", proof.get("log"))

    def test_equivalence_with_multiple_encodings_per_point(self):
        problem = load(FILES / "problem.json")
        plan = same(problem)
        t = plan["links"][0]
        problem["decisions"]["bit"] = {"type": "Nat", "domain": [0, 1]}
        plan["problems"]["expanded"] = problem
        t["target"] = dict(t["target"], problem="expanded")
        t["relation"] = ["==", "src_x", "dst_x"]
        t["forward"]["map"] = None
        chain = bind(SOURCE, plan)
        self.assertEqual(chain.plan("equivalent")["target_requirements"], [])
        result = lift(chain, EMPTY, goal="equivalent")
        self.assertEqual(result["links"][0]["checked"], dict(forward=3, recovery=6))
        self.assertEqual(result["conclusions"], ["equivalent"])
        self.assertIsNone(result["point"])
        proof = kernel(SOURCE, plan, EMPTY, goal="equivalent")
        self.assertEqual(proof["status"], "kernel_transform_checked", proof.get("log"))

    def test_vector_equivalence_with_region_lp_witness_and_maximization(self):
        spec = same(load(EX / "knapsack.json"))
        spec["links"][0]["forward"]["map"]["x"] = ["tabulate", "k", ["at", "src_x", "k"]]
        steps = [derive(PACK).step(load(EX / "lp/pack.witness.json")),
                 dict(rule="point", point=load(EX / "pack.point.json"))]
        terminal = dict(region_proof=bundle(PACK, steps, 0, close=True))
        result = verify(PACK, spec, terminal, goal="equivalent")["result"]
        self.assertEqual(result["bounds"], dict(lower=15, upper=15))
        self.assertIn("optimal", result["conclusions"])
        proof = kernel(PACK, spec, terminal, goal="equivalent")
        self.assertEqual(proof["status"], "kernel_transform_checked", proof.get("log"))
        self.assertIn("sameBounds", proof["axioms"])
        spec["links"][0]["recovery"] = None
        upper = verify(PACK, spec, terminal, goal="upper")["result"]
        self.assertEqual(upper["bounds"], dict(lower=None, upper=15))
        spec = same(load(EX / "knapsack.json"))
        spec["links"][0]["forward"] = None
        lower = verify(PACK, spec, terminal, goal="lower")["result"]
        self.assertEqual(lower["bounds"], dict(lower=15, upper=None))
        with self.assertRaisesRegex(Diagnostic, "E_TRANSFER"):
            verify(PACK, spec, terminal, goal="equivalent")

    def test_forward_infeasibility_and_budget(self):
        plan = same(load(EX / "search/impossible.json"))
        plan["links"][0]["recovery"] = None
        evidence = dict(EMPTY, infeasible=True)
        result = verify(IMPOSSIBLE, plan, evidence, goal="infeasible")
        out = dict(kind="infeasible", certificate=result["certificate"])
        self.assertEqual(check_exit(contract(IMPOSSIBLE), IMPOSSIBLE, out)["conclusion"], "infeasible")
        proof = kernel(IMPOSSIBLE, plan, evidence, goal="infeasible")
        self.assertEqual(proof["status"], "kernel_transform_checked", proof.get("log"))
        self.assertIn("emptySource", proof["axioms"])
        with patch("formal.transform.build", side_effect=RuntimeError("offline")):
            self.assertEqual(kernel(SOURCE, PLAN, END)["status"], "unknown")
