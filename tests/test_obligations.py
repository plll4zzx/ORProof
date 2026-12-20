"""Exercise proof reuse and adversarial paths of one frozen family."""
from copy import deepcopy
from pathlib import Path
from unittest import TestCase

from core.agent_worker import bind
from core.math import Diagnostic, load
from core.program import lower
from core.program.draft import compile_draft
from formal import kernel
from formal.obligations import Prover
from formal.path_goals import Generator
from frontends.obligations import review
from frontends.program_text import parse


D = Path(__file__).resolve().parents[1]/"examples"
FOLDER = D/"program/obligations"
SPEC = dict(problem=load(D/"step_capacity.json"), contract=load(D/"contracts/family_optimal.json"),
            analysis=load(D/"analysis/increments.json"), data=load(FOLDER/"inputs.json"))
BASE, UNFILLED, PREFER_TWO, GUARD, MISSING = SOURCES = [
    (FOLDER/(name+".orp")).read_text(encoding="utf8")
    for name in ("base","unfilled","prefer_two","guard","missing")]


def outstanding(row):
    return [n for n in row["goals"] if n["status"] != "proved"]


class PathChecks(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = review(SPEC, SOURCES, audit=True)
        cls.base, cls.hole, cls.score, cls.guard, cls.missing = cls.report["revisions"]

    def test_cold_and_incremental(self):
        self.assertTrue(self.report["cold_checked"])
        self.assertEqual([r["status"] for r in self.report["revisions"]],
                         ["proved","blocked","proved","open","open"])
        self.assertEqual(len(self.base["goals"]),10)
        self.assertIn("checkedPaths",self.base["axioms"])
        for r in self.report["revisions"]:
            for deps in r["axioms"].values():
                self.assertLessEqual(set(deps), {"Classical.choice","Quot.sound","propext"})
            self.assertEqual(r["scope"],self.base["scope"])
            self.assertEqual("checkedPaths" in r["axioms"],r["all_paths"]["status"]=="proved")

    def test_named_preference_is_not_an_executable_literal(self):
        task,_ = bind(SPEC)
        tree = parse(UNFILLED)[0]
        with self.assertRaisesRegex(Diagnostic,"E_OPERATOR"):
            lower(task.contract.problem,tree)
        self.assertNotEqual(compile_draft(task.contract.problem,tree).id,
                            lower(task.contract.problem,parse(BASE.replace("prefer delta","prefer 0"))[0]).id)
        goal, = outstanding(self.hole)
        self.assertEqual((goal["kind"],goal["hole"]),("selector","order"))
        self.assertEqual(goal["domain"]["extent"],3)
        self.assertEqual(goal["visible"],["capacity","@0","@1"])
        self.assertEqual(self.hole["bindings"]["locals"][1]["name"],"delta")
        self.assertEqual(self.hole["cases"],[])
        self.assertEqual(self.hole["work"]["calls"],0)
        self.assertEqual(self.hole["all_paths"],self.base["all_paths"])
        self.assertTrue(all(x["access"]=="start" for x in self.hole["visibility"]))

    def test_order_changes_default_but_not_all_paths(self):
        self.assertEqual(self.score["all_paths"],self.base["all_paths"])
        self.assertEqual([c["kind"] for c in self.score["from_base"] if c["change"]!="retained"],
                         ["selector"])
        self.assertTrue(self.score["work"]["root_hit"])
        self.assertEqual(len(self.score["work"]["hits"]),9)
        self.assertEqual(self.base["cases"][1]["default"]["actions"],[1,1])
        self.assertEqual(self.score["cases"][1]["default"]["actions"],[2])
        self.assertNotEqual(self.score["delivery"],self.base["delivery"])

    def test_stricter_guard_has_no_move(self):
        goal, = outstanding(self.guard)
        self.assertEqual(goal["kind"],"progress")
        self.assertFalse(self.guard["work"]["root_hit"])
        self.assertCountEqual([c["kind"] for c in self.guard["from_base"] if c["change"]=="retained"],
                              ["init","rank_nonnegative","exit_optimal","exit_feasible"])
        witness = self.guard["cases"][0]["witness"]
        self.assertEqual(witness["diagnostic"]["code"],"E_NO_ACTION")
        self.assertEqual(witness["source"]+"/3",goal["path"])

    def test_omitted_branch_default_success_is_insufficient(self):
        goal, = outstanding(self.missing)
        self.assertEqual(goal["kind"],"rank_decrease")
        self.assertEqual(goal["route"][-1]["edge"],"else")
        case = self.missing["cases"][1]
        self.assertEqual(case["default"]["status"],"execution_checked")
        witness = case["witness"]
        self.assertEqual(witness["source"],goal["rank_source"])
        self.assertEqual(witness["choices"][0]["allowed"],[1,2])
        self.assertEqual(witness["actions"],[2])
        self.assertEqual(witness["diagnostic"]["code"],"E_RANK")
        self.assertNotIn(goal["label"],self.missing["axioms"])
        self.assertEqual(len([c for c in self.missing["from_base"] if c["change"]=="retained"]),8)

    def test_runtime_coverage_is_not_a_family_proof(self):
        fixed = deepcopy(SPEC)
        fixed["contract"]["actions"] = "fixed"
        first, second, last = review(fixed,[BASE,PREFER_TWO,MISSING])["revisions"]
        self.assertNotEqual(first["scope"],self.base["scope"])
        self.assertTrue(second["work"]["root_hit"])
        self.assertNotEqual(first["delivery"]["selector"],second["delivery"]["selector"])
        self.assertTrue(all(c["status"]=="instance_checked" for c in last["cases"]))
        self.assertEqual(last["status"],"open")

    def test_reachable_statement_hole_and_unreachable_hole(self):
        reachable = BASE.replace("update count = count + delta","?repair")
        dead = BASE.replace("    if delta == 1","    if delta == 0\n      ?repair\n    if delta == 1")
        bad, ok = review(SPEC,[reachable,dead])["revisions"]
        self.assertEqual(outstanding(bad)[0]["hole"],"repair")
        self.assertEqual(bad["status"],"blocked")
        self.assertEqual(bad["cases"][1]["witness"]["diagnostic"]["code"],"E_HOLE")
        self.assertEqual(ok["status"],"proved")
        self.assertTrue(any(n["kind"]=="fill" for n in ok["goals"]))

    def test_fallback_parallel_update_and_early_exit(self):
        fallback = GUARD.replace("    if delta", "    else\n      update delta = 1\n    if delta")
        parallel = BASE.replace("update count = count + delta","update delta = 0, count = count + delta")
        early = BASE.replace("    if delta == 1","    if delta == 1 and capacity == 2\n"
                             "      return x = 1\n    if delta == 1")
        for r in review(SPEC,[fallback,parallel,early])["revisions"]:
            self.assertEqual(r["status"],"proved")
            self.assertTrue(all(c["status"]=="instance_checked" for c in r["cases"]))

    def test_minimization_exits_and_runtime_budget(self):
        spec = deepcopy(SPEC)
        spec["problem"].update(direction="minimize", objective=["-",7,"x"])
        spec["data"] = [dict(capacity=n) for n in (2,14)]
        ok, costly, infeasible = review(spec,[BASE, BASE.replace("return x = count","return x = 0"),
                                             BASE.replace("return x = count","return x = 7")])["revisions"]
        self.assertEqual(ok["cases"][1]["paths"],21)
        self.assertEqual(ok["cases"][1]["status"],"instance_checked")
        self.assertEqual(outstanding(costly)[0]["kind"],"exit_optimal")
        self.assertEqual(outstanding(infeasible)[0]["kind"],"exit_feasible")
        short, = review(spec,[BASE], fuel=200)["revisions"]
        self.assertEqual(short["cases"][1]["status"],"unknown")
        self.assertEqual(short["cases"][1]["witness"]["diagnostic"]["code"],"E_FUEL")
        self.assertEqual(short["all_paths"],ok["all_paths"])

    def test_stronger_membership_is_open(self):
        stronger = deepcopy(SPEC)
        stronger["analysis"]["algorithm_class"]["membership"] = "deterministic_total"
        r, = review(stronger,[BASE])["revisions"]
        self.assertEqual(r["status"],"open")
        self.assertEqual(r["diagnostic"]["path"],"/analysis/algorithm_class/membership")

    def test_hidden_input_cannot_inherit(self):
        hidden = deepcopy(SPEC)
        hidden["analysis"]["computation"]["observations"]["capacity"].update(when="hidden",granularity="none")
        r, = review(hidden,[BASE])["revisions"]
        self.assertEqual(r["status"],"open")
        self.assertTrue(r["structural"])
        self.assertFalse(r["cases"])
        self.assertEqual(r["visibility"][0]["access"],"forbidden_if_reached")

    def test_invalid_archive_and_failure_never_become_cache_entries(self):
        task,_ = bind(SPEC)
        program = compile_draft(task.contract.problem,parse(MISSING)[0])
        engine = Prover()
        initial = engine.check(program,task)
        again = engine.check(program,task)
        self.assertEqual(initial["goals"],again["goals"])
        self.assertFalse(again["work"]["root_hit"])
        self.assertEqual(again["work"]["modules"][0]["declarations"],[outstanding(again)[0]["label"]])
        with self.assertRaisesRegex(Diagnostic,"E_REPLAY"):
            review(SPEC,[UNFILLED],replay=None)

    def test_lean_rejects_unaccounted_branch(self):
        task,_ = bind(SPEC)
        program = compile_draft(task.contract.problem,parse(BASE)[0])
        header, nodes, definitions, target, proof = Generator(program,task).generate()
        leaf = next(n for n in nodes if n["kind"]=="rank_decrease")
        declarations = "".join(f"theorem {n['label']} {n['proposition']} := {n['proof']}\n"
                               for n in nodes if n is not leaf)
        source = header+declarations+definitions+f"theorem checkedPaths {target} := {proof}\n"
        result,_,log = kernel.check_module(kernel.ROOT,source+"run_cmd ORProof.audit `checkedPaths\n",["checkedPaths"])
        self.assertNotEqual(result,"accepted")
        self.assertIn(leaf["label"],log)
