"""P4-01. Replay without the legacy verifier, a solver or candidate execution."""
from copy import deepcopy
from itertools import product
from pathlib import Path
import unittest
from unittest.mock import patch

from core.contracts import check_exit, declare_contract
from core.math import Diagnostic, canonical, load
from core.problem import declare
from core.search.boxes import Ledger
from core.search.proofs import bundle, replay
from formal.kernel import ROOT, check_module, lake
from frontends.regions import combine, translate

EX = Path(__file__).resolve().parents[1] / "examples"
OLD = EX.parent / "legacy"
RESULTS = OLD / "results"
JOBS = declare(load(EX / "two_machines.json")).bind(load(OLD / "models/five_jobs.json"))
PACK = declare(load(EX / "knapsack.json")).bind(load(EX / "items.json"))
TOUR = declare(load(EX / "search/tour.json")).bind(load(EX / "search/distances.json"))
IMPOSSIBLE = declare(load(EX / "search/impossible.json")).bind({})
TIES = declare(load(EX / "search/ties.json")).bind({})
CASES = {"schedule": (JOBS, (3, 7), 6), "knapsack": (PACK, (12, 27), 15),
         "tsp": (TOUR, (7, 35), 34), "impossible": (IMPOSSIBLE, (None, None), None)}


def contract(instance):
    return declare_contract(instance.problem, load(EX / "contracts/decision.json"), [instance])


def tree(name, kind):
    return load(RESULTS / f"{name}-{kind}.json")


class Regions(unittest.TestCase):
    def test_audit_mathematical_rules(self):
        build = lake(ROOT, "build", "ORProof.Regions", "ORProof.Audit")
        self.assertEqual(build.returncode, 0, build.stdout)
        names = ["ORProof.Regions." + s for s in ("restrict", "tighten", "cover", "exhaust", "prune",
                 "close", "strictPrune", "improve", "collect", "allOptima", "average")]
        code = "import ORProof.Regions\nimport ORProof.Audit\n"
        code += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
        status, _, log = check_module(ROOT, code, names)
        self.assertEqual(status, "accepted", log)

    def test_typed_models_match_archive_on_every_assignment(self):
        # Comparison oracle in this test only. The replay path does not use the old parser.
        from legacy.orproof_core.model import Model, interval
        for name, (instance, _, _) in CASES.items():
            model = Model((OLD / "models" / (name + ".orp")).read_text(encoding="utf8"))
            layout = Ledger(instance).layout
            self.assertEqual(model.sign, 1 if instance.problem.direction == "minimize" else -1)
            self.assertEqual(tuple(model.box.values()), layout.root)
            for values in product(*(range(a, b+1) for a, b in layout.root)):
                box = {k: (v, v) for k, v in zip(model.box, values)}
                current = instance.evaluate(layout.unpack(values))
                self.assertEqual(model.lower(box) is not None, current.feasible, (name, values))
                self.assertEqual(interval(model.obj, box)[0] * model.sign, current.objective, (name, values))

    def test_eight_archived_trees_and_contract_exits(self):
        with patch("core.contracts.check.decision_domain", side_effect=AssertionError("enumeration")), \
                patch("core.program.runtime._Machine.execute", side_effect=AssertionError("search")):
            for name, (instance, limits, value) in CASES.items():
                for mode in ("fast", "exact"):
                    with self.subTest(name=name, mode=mode):
                        proof = translate(instance, tree(name, mode), close=mode == "exact")
                        r = replay(instance, proof)
                        lo, hi = limits if mode == "fast" else (value, value)
                        self.assertEqual(r["bounds"], dict(lower=lo, upper=hi))
                        self.assertEqual(r["program_theorem"], "open")
                        if value is None:
                            self.assertEqual(r["conclusion"], "infeasible")
                            out = dict(kind="infeasible", certificate=proof)
                        else:
                            out = dict(kind="solution", certificate=proof, point=r["point"])
                        if value is not None and mode == "fast":
                            self.assertEqual(r["conclusion"], "feasible")
                            with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                                check_exit(contract(instance), instance, out, limit=1)
                            continue
                        result = check_exit(contract(instance), instance, out, limit=1)
                        self.assertEqual(result["coverage"], "region_proof")
                        self.assertEqual(result["conclusion"], "optimal" if value is not None else "infeasible")
                        self.assertEqual(result.get("objective"), value)

    def test_five_jobs_without_search(self):
        with patch("core.contracts.check.decision_domain", side_effect=AssertionError("enumeration")), \
                patch("core.program.runtime._Machine.execute", side_effect=AssertionError("search")):
            proof = translate(JOBS, tree("schedule", "fast"))
            middle = combine(JOBS, proof, average="m")
            final = combine(JOBS, middle, legacy_point=load(OLD / "models/schedule.point.json"), close=True)
            self.assertEqual([list(replay(JOBS, p)["bounds"].values()) for p in (proof, middle, final)],
                             [[3, 7], [6, 7], [6, 6]])
            result = replay(JOBS, final)
            self.assertEqual(result["point"], {"m": [0, 0, 1, 1, 1]})
            out = dict(kind="solution", point=result["point"], certificate=final)
            self.assertEqual(check_exit(contract(JOBS), JOBS, out, limit=1)["objective"], 6)
            out["point"] = {"m": [0, 1, 0, 1, 0]}
            with self.assertRaisesRegex(Diagnostic, "E_EXIT"):
                check_exit(contract(JOBS), JOBS, out)
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                replay(JOBS.problem.bind(dict(n=5, p=[3, 3, 3, 2, 2])), final)
            with self.assertRaisesRegex(Diagnostic, "E_BOUND"):
                replay(PACK, combine(PACK, translate(PACK, tree("knapsack", "fast")), average="x"))

    def test_scope_no_upward_inheritance_and_no_scores(self):
        proof = translate(JOBS, tree("schedule", "exact"))
        steps = proof["steps"]
        child = steps[-1]["children"][0]
        root = steps[-1]["box"]
        with self.assertRaisesRegex(Diagnostic, "E_REGION"):
            replay(JOBS, dict(proof, root=child))
        for row, code in [
                (dict(rule="restrict", source=child, box=root), "E_REGION"),
                (dict(rule="tighten", left=child, right=proof["root"]), "E_REGION"),
                (dict(rule="score", box=root, value=99), "E_RULE"),
                (dict(rule="prune", bound=True, incumbent=0), "E_REFERENCE"),
                (dict(rule="prune", bound=child, incumbent=child), "E_PRUNE"),
                (dict(rule="prune", bound=child, incumbent=0, score=99), "E_UNKNOWN"),
                (dict(rule="empty", box=root), "E_EMPTY"),
                (dict(rule="interval", box=[[0, 3]] * 5), "E_REGION"),
                (dict(rule="restrict", source=len(steps), box=root), "E_REFERENCE")]:
            with self.subTest(row=row), self.assertRaisesRegex(Diagnostic, code):
                replay(JOBS, dict(proof, steps=steps + [row]))
        for children in ([child], [child, child], [child, steps[-2]["children"][0]]):
            bad = steps[:-1] + [dict(steps[-1], children=children)]
            with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                replay(JOBS, dict(proof, steps=bad))
        self.assertEqual(replay(JOBS, dict(proof, steps=steps + [
            dict(rule="restrict", source=proof["root"], box=[[0, 0]] * 5)]))["trace"][-1]["dual"], 6)

    def test_legacy_malformed_nodes_are_not_repaired(self):
        fast = tree("schedule", "fast")
        for replacement in ("cut", "point", "empty", "score", ["x", ["open", "open"]],
                            ["m[0]", ["open"]], ["m[0]", [["m[0]", ["open", "open"]], "open"]]):
            with self.subTest(replacement=replacement), self.assertRaises(Diagnostic):
                replay(JOBS, translate(JOBS, dict(fast, tree=replacement)))
        for bad in (dict(fast, point=None), dict(fast, point={}), dict(fast, score=7)):
            with self.assertRaises(Diagnostic):
                replay(JOBS, translate(JOBS, bad))
        with self.assertRaisesRegex(Diagnostic, "E_FEASIBILITY"):
            replay(IMPOSSIBLE, translate(IMPOSSIBLE, dict(point=dict(x=1), tree="open")))

    def test_strict_prune_only_when_all_ties_required(self):
        proof = load(EX / "search/ties.proof.json")
        self.assertEqual(replay(TIES, proof, goal="all")["optima"], [dict(x=0), dict(x=1)])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay(TIES, proof)
        # The bound at x=1 equals the incumbent. A numeric equality cannot enumerate that tie.
        steps = deepcopy(proof["steps"])
        steps[1] = dict(rule="interval", box=[[1, 1]])
        partial = dict(proof, steps=steps, close=False)
        result = replay(TIES, partial, goal="all")
        self.assertEqual(result["conclusion"], "optimal")
        self.assertFalse(result["complete"])
        self.assertIsNone(result["optima"])
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            replay(TIES, dict(partial, close=True), goal="all")
        steps.insert(4, dict(rule="prune", bound=1, incumbent=0))
        steps[-1]["children"] = [0, 4, 3]
        with self.assertRaisesRegex(Diagnostic, "E_PRUNE"):
            replay(TIES, dict(partial, root=5), goal="all")
        one = bundle(TIES, steps, 5, close=True)
        self.assertTrue(replay(TIES, one)["complete"])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            replay(TIES, one, goal="all")

    def test_maximize_all_and_disjoint_cover(self):
        spec = load(EX / "search/ties.json")
        spec.update(direction="maximize", objective=["-", 0, spec["objective"]])
        instance = declare(spec).bind({})
        steps = load(EX / "search/ties.proof.json")["steps"]
        steps[-1]["children"].reverse()
        proof = bundle(instance, steps, 4, goal="all", close=True)
        self.assertEqual(replay(instance, proof, goal="all")["optima"], [dict(x=0), dict(x=1)])
        steps[2] = dict(rule="interval", box=[[1, 2]])
        with self.assertRaisesRegex(Diagnostic, "E_PRUNE"):
            replay(instance, proof, goal="all")

    def test_overlapping_slices_for_bounds_only(self):
        steps = [dict(rule="interval", box=[[0, 1]]), dict(rule="interval", box=[[1, 2]]),
                 dict(rule="cover", box=[[0, 2]], axis=0, children=[0, 1])]
        self.assertEqual(replay(TIES, bundle(TIES, steps, 2))["bounds"]["lower"], 0)
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            replay(TIES, bundle(TIES, steps, 2, goal="all"), goal="all")
        steps[0]["box"], steps[1]["box"] = [[0, 0]], [[2, 2]]
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            replay(TIES, bundle(TIES, steps, 2))

    def test_average_rounding_and_repeated_coordinates(self):
        spec = load(EX / "two_machines.json")
        for direction, op, sign in (("minimize", "max", 1), ("maximize", "min", -1)):
            spec["direction"] = direction
            spec["objective"][0] = op
            i = declare(spec).bind(dict(n=3, p=[1, 1, 1]))
            avg = dict(rule="average", variable="m", box=canonical(Ledger(i).root.box))
            report = replay(i, bundle(i, [avg], 0))
            self.assertEqual(report["trace"][0]["dual"], 2 if sign == 1 else 1)
        spec["objective"][2][3][2][2][2] = 0
        i = declare(spec).bind(dict(n=3, p=[1, 1, 1]))
        result = replay(i, bundle(i, [avg], 0))
        for m in product((0, 1), repeat=3):
            self.assertLessEqual(i.evaluate(dict(m=m)).objective, result["bounds"]["upper"])
