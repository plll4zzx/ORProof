"""Finite search semantics, independent rule replay and malicious mutations."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random
import unittest
from unittest.mock import patch

from core.analysis import declare_analysis
from core.contracts import check_exit, declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.problem.domain import decision_domain
from core.program import explore, lower, replay, run
from core.search import Ledger
from frontends.program_text import parse

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"
TEXT = (EX / "program/boxes.orp").read_text(encoding="utf8")
MODEL = declare(load(EX / "knapsack.json"))
PACK = MODEL.bind(load(EX / "items.json"))
JOBS = declare(load(EX / "two_machines.json")).bind(load(ROOT / "legacy/models/five_jobs.json"))


def task(instance, steps=None, online=False):
    spec = load(EX / "contracts/decision.json")
    if steps is not None:
        spec.update(stop="bounded", steps=steps)
    contract = declare_contract(instance.problem, spec, [instance])
    model = load(EX / ("analysis/online.json" if online else "analysis/offline.json"))
    if not online:
        obs = model["computation"]["observations"]
        model["computation"]["observations"] = {p.name: obs["n"] for p in instance.problem.params}
    return declare_analysis(contract, model)


def program(instance, text=TEXT):
    return lower(instance.problem, parse(text)[0])


def execute(instance=PACK, steps=None, text=TEXT, **kwargs):
    return run(program(instance, text), task(instance, steps), instance, **kwargs)


def brute(instance):
    _, points = decision_domain(instance, 100000)
    values = [e.objective for e in map(instance.evaluate, points) if e.feasible]
    return (min if instance.problem.direction == "minimize" else max)(values) if values else None


class SearchProgram(unittest.TestCase):
    def test_same_program_min_and_max(self):
        for instance, expected in [(JOBS, 6), (PACK, 15)]:
            with self.subTest(expected=expected):
                # No fall-back to point enumeration even during independent replay.
                with patch("core.contracts.check.decision_domain", side_effect=AssertionError("enumeration")):
                    r = execute(instance, limit=1)
                    self.assertEqual(r["status"], "execution_checked")
                    self.assertEqual(r["exit"]["objective"], expected)
                    self.assertEqual(r["exit"]["bounds"], dict(lower=expected, upper=expected))
                    self.assertEqual(r["exit"]["frontier_size"], 0)
                    self.assertEqual(r["exit"]["coverage"], "box_cover")
                    self.assertLess(r["exit"]["checked_points"], 32)
                    self.assertEqual(r["family"], "open")
                    self.assertEqual(replay(program(instance), task(instance), instance,
                                            json.loads(json.dumps(r)), limit=1), r)
                    history = [e["rank"] for e in r["trace"] if "rule" in e]
                    self.assertTrue(all(x > y for x, y in zip(history, history[1:])))
                    self.assertEqual(history[-1], 0)
                self.assertEqual(brute(instance), expected)

    def test_limit_preserves_both_sides_and_frontier(self):
        r = execute(steps=100)
        self.assertEqual(r["status"], "partial_checked")
        self.assertEqual(r["counts"]["steps"], 95)
        self.assertEqual(r["exit"]["bounds"], dict(lower=15, upper=27))
        self.assertEqual(r["exit"]["conclusion"], "feasible")
        self.assertEqual(r["exit"]["frontier_size"], 3)
        t = task(PACK, 100)
        e = explore(program(PACK), t, PACK)
        self.assertEqual(e["status"], "partial_checked")
        self.assertEqual(e["family"], "open")
        for instance in (PACK, JOBS):
            optimum = brute(instance)
            for steps in (5, 14, 55, 86, 137, 220, 500):
                with self.subTest(case=instance.id, steps=steps):
                    result = execute(instance, steps)
                    self.assertIn(result["status"], ("partial_checked", "execution_checked"))
                    self.assertLessEqual(result["counts"]["steps"], steps)
                    bounds = result["exit"]["bounds"]
                    if bounds["lower"] is not None:
                        self.assertLessEqual(bounds["lower"], optimum)
                    if bounds["upper"] is not None:
                        self.assertGreaterEqual(bounds["upper"], optimum)
                    if steps == 5:
                        self.assertEqual(result["exit"]["conclusion"], "unknown")
                    if steps == 500:
                        self.assertEqual(result["exit"]["conclusion"], "optimal")

    def test_selection_order_and_user_split(self):
        alt = TEXT.replace("at q - 1", "at 0").replace("on q_first", "on q_last values(1, 0)")
        r = execute(text=alt)
        self.assertEqual(r["exit"]["objective"], 15)
        self.assertNotEqual(r["program"], program(PACK).id)
        self.assertEqual(r["output"]["certificate"]["events"][0]["values"], [1, 0])
        for values in ("0", "0, 0", "0, 1, 2", "-1, 0"):
            bad = execute(text=TEXT.replace("on q_first", "on q_first values(" + values + ")"))
            self.assertEqual(bad["diagnostic"]["code"], "E_COVERAGE")
            self.assertNotIn("output", bad)
            self.assertEqual(bad["interrupted_search"]["events"], [])
            self.assertEqual(len(bad["interrupted_search"]["frontier"]), 1)

    def test_illegal_rules(self):
        for stmt, code in (("prune q", "E_PRUNE"), ("exclude q", "E_EMPTY"), ("visit q", "E_LEAF"),
                           ("focus q at q", "E_INDEX"), ("suspend q", "E_EXIT")):
            text = TEXT.replace("split q on q_first", stmt)
            r = execute(text=text)
            self.assertEqual(r["diagnostic"]["code"], code)
        r = execute(text="program v1\nalgorithm Bad() implements host\n  frontier q\n  finish q")
        self.assertEqual(r["diagnostic"]["code"], "E_COVERAGE")
        r = execute(text=TEXT.replace("focus q at q - 1", "assert true").replace("if q_empty", "if true"))
        self.assertEqual(r["diagnostic"]["code"], "E_REGION")
        with self.assertRaisesRegex(Diagnostic, "E_EXIT"):
            program(PACK, TEXT.replace("finish q", "return x = w"))
        with self.assertRaisesRegex(Diagnostic, "E_FRONTIER"):
            program(PACK, TEXT.replace("frontier q", "state i = 0\n  frontier q"))

    def test_abort_keeps_selected_region_without_partial_exit(self):
        # Exhaust the host budget at several points in the middle of a replacement.
        for fuel in (175, 220, 260, 360, 510):
            r = execute(fuel=fuel)
            self.assertEqual(r["status"], "unknown")
            self.assertNotIn("output", r)
            state = r["interrupted_search"]
            self.assertTrue(state["frontier"])
            # Only a separately supplied bounded host may check the preserved cover.
            record = dict(kind="partial", certificate=state)
            self.assertEqual(check_exit(task(PACK, 100).contract, PACK, record)["coverage"], "box_cover")
            with self.assertRaisesRegex(Diagnostic, "E_CHOICE"):
                check_exit(task(PACK).contract, PACK, record)
        err = execute(steps=2)
        self.assertEqual(err["diagnostic"]["code"], "E_RESOURCE")
        self.assertNotIn("output", err)
        self.assertEqual(len(err["interrupted_search"]["frontier"]), 1)

    def test_hole_and_permissions(self):
        incomplete = program(PACK, TEXT.replace("focus q at q - 1", "?order"))
        goals = incomplete.obligations(task(PACK))
        self.assertTrue({"child_coverage", "valuation", "root_bounds", "region_empty", "region_bound",
                         "global_closure", "fill"} <= {g["kind"] for g in goals})
        r = run(incomplete, task(PACK), PACK)
        self.assertEqual(r["status"], "blocked")
        p = program(JOBS)
        self.assertEqual(p.read_sets()["Boxes"]["direct"], ["n", "p"])
        r = run(p, task(JOBS, online=True), JOBS, arrived={"p": 1})
        self.assertEqual(r["diagnostic"]["code"], "E_VISIBILITY")
        self.assertNotIn("output", r)

    def test_bound_closure_without_exhaustion(self):
        i = MODEL.bind(dict(n=3, capacity=9, w=[1, 1, 1], v=[0, 0, 0]))
        r = execute(i, 500)
        self.assertEqual(r["exit"]["conclusion"], "optimal")
        self.assertGreater(r["exit"]["frontier_size"], 0)
        self.assertEqual(r["exit"]["checked_points"], 1)
        partial = execute(i, 500, TEXT.replace("if q_bounded and q_closed\n      finish q",
                                             "if q_bounded and q_closed\n      suspend q"))
        self.assertEqual(partial["exit"]["conclusion"], "optimal")
        self.assertEqual(partial["status"], "partial_checked")

    def test_infeasible_and_empty_decisions(self):
        spec = load(EX / "knapsack.json")
        spec["constraints"] = [["==", ["*", 2, ["at", "x", 0]], 1]]
        i = declare(spec).bind(dict(n=1, capacity=0, w=[1], v=[2]))
        result = execute(i)
        self.assertEqual(result["exit"]["conclusion"], "infeasible")
        self.assertEqual(result["exit"]["transitions"], 3)
        self.assertFalse(result["output"]["certificate"]["frontier"])
        cut = execute(i, 5)
        self.assertEqual(cut["exit"]["conclusion"], "unknown")
        self.assertIsNone(cut["exit"]["incumbent"])
        empty = MODEL.bind(dict(n=0, capacity=0, w=[], v=[]))
        self.assertEqual(execute(empty)["exit"]["objective"], 0)


class RegionEvidence(unittest.TestCase):
    def test_five_job_archive_without_solver(self):
        saved = load(EX / "program/five_jobs.exit.json")
        with patch("core.program.runtime._Machine.execute", side_effect=AssertionError("ran program")), \
                patch("core.contracts.check.decision_domain", side_effect=AssertionError("enumerated")):
            r = check_exit(task(JOBS).contract, JOBS, saved, limit=1)
        self.assertEqual((r["objective"], r["checked_points"], r["transitions"]), (6, 4, 39))
        self.assertEqual(saved, execute(JOBS)["output"])

    def test_independent_replay_and_mutations(self):
        t = task(PACK).contract
        saved = execute()["output"]
        with patch("core.program.runtime._Machine.execute", side_effect=AssertionError("ran program")):
            self.assertEqual(check_exit(t, PACK, saved, limit=1)["objective"], 15)
        for key in ("direction", "root", "frontier", "bounds", "incumbent", "remaining_rank", "instance"):
            altered = deepcopy(saved)
            altered["certificate"][key] = None
            with self.subTest(key=key), self.assertRaises(Diagnostic):
                check_exit(t, PACK, altered)
        for rule, key in (("prune", "dual"), ("prune", "incumbent"), ("exclude", "constraints"),
                          ("split", "children"), ("visit", "objective"), ("visit", "point")):
            altered = deepcopy(saved)
            row = next(e for e in altered["certificate"]["events"] if e["op"] == rule)
            row[key] = None
            with self.subTest(rule=rule, key=key), self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                check_exit(t, PACK, altered)
        for mutation in ("drop", "reuse", "alter", "truncate", "wrong_exit"):
            altered = deepcopy(saved)
            events = altered["certificate"]["events"]
            if mutation == "drop":
                events[0]["values"].pop()
            elif mutation == "reuse":
                events[1]["region"] = events[0]["region"]
            elif mutation == "alter":
                events[1]["region"] = events[0]["children"][0]
            elif mutation == "truncate":
                del events[1:]
            else:
                altered["kind"] = "infeasible"
            with self.subTest(mutation=mutation), self.assertRaises(Diagnostic):
                check_exit(t, PACK, altered)
        other = MODEL.bind(dict(n=5, capacity=4, w=[2]*5, v=[1]*5))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            check_exit(task(other).contract, other, saved)

    def test_omit_region_or_claim_finished(self):
        for change in ("pending", "bound", "claim", "erase"):
            value = execute(steps=100)["output"]
            cert = value["certificate"]
            if change == "pending":
                cert["frontier"].pop()
            elif change == "bound":
                cert["bounds"]["upper"] = 15
            elif change == "claim":
                value.update(kind="solution", point=cert["incumbent"])
            else:
                cert["frontier"] = []
                value.update(kind="infeasible")
            with self.subTest(change=change), self.assertRaises(Diagnostic):
                check_exit(task(PACK, 100).contract, PACK, value)

    def test_negative_rational_multi_axis(self):
        data = dict(schema="orproof.problem.v1", params={}, assumptions=[],
                    decisions=dict(a=dict(type="Int", domain=[-2, 1]),
                                   b=dict(type=["Vec", 2, "Nat"], domain=[0, 2])),
                    constraints=[["or", ["<", "a", 0], ["<=", ["at", "b", 0], 1]]],
                    direction="minimize", objective=["+", ["*", {"rat": [-1, 3]}, "a"],
                        ["*", ["-", ["at", "b", 0], 1], ["-", ["at", "b", 1], 1]]])
        for direction in ("minimize", "maximize"):
            i = declare(dict(data, direction=direction)).bind({})
            r = execute(i)
            self.assertEqual(r["exit"]["objective"], {"rat": [brute(i).numerator, brute(i).denominator]})
            bound = Ledger(i).root.dual
            self.assertIsInstance(bound, Fraction)
            self.assertTrue(bound <= brute(i) if direction == "minimize" else brute(i) <= bound)

    def test_differential_random_and_interval_enclosures(self):
        rng = Random(450)
        for n in range(6):
            for _ in range(6):
                i = MODEL.bind(dict(n=n, capacity=rng.randrange(8), w=[rng.randrange(5) for j in range(n)],
                                    v=[rng.randrange(-5, 9) for j in range(n)]))
                result = execute(i)
                self.assertEqual(result["exit"]["objective"], brute(i))
                ledger = Ledger(i)
                # Independent pointwise audit of every bound, including excluded regions.
                for rule in result["output"]["certificate"]["events"]:
                    parent = ledger.pending[rule["region"]]
                    for x in product(*(range(a, b+1) for a, b in parent.box)):
                        point = i.evaluate(dict(x=x))
                        self.assertLessEqual(point.objective, parent.dual)
                        self.assertFalse(point.feasible and parent.excluded)
                    ledger.transition(rule["region"], rule["op"], axis=rule.get("axis"), values=rule.get("values"))
                self.assertEqual(ledger.rank, 0)
