"""Independently challenge universal bounds, recursive contracts and concrete correspondence."""
from copy import deepcopy
import json
from unittest import TestCase
from unittest.mock import patch

from core.agent_worker import bind
from core.math import Diagnostic, identity
from core.program import explore, lower
from formal import family_cost, kernel
from frontends import family_cost as cli
from frontends.program_text import parse
from tests.test_obligations import BASE, FOLDER, SPEC

RECURSIVE, NESTED, COMBINED = [(FOLDER/(name+".orp")).read_text(encoding="utf8")
                               for name in ("recursive","nested","combined")]
CONTRACT = json.dumps(SPEC["contract"])


def compile_family(source, spec=SPEC):
    task,cases = bind(spec)
    program = lower(task.contract.problem,parse(source)[0])
    return family_cost.Generator(program,task),program,task,cases


class FamilyTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.FamilyCost", "ORProof.StackPaths",
                    "ORProof.Expected").check_returncode()

    def audit(self, generated, expected=None):
        text,names,report = generated
        status,axioms,log = kernel.audited_module(kernel.ROOT,text,names)
        if expected:
            self.assertNotEqual(status, "accepted")
            self.assertIn(expected,log,log[:420])
        else:
            self.assertEqual(status, "accepted", log[:460])
            for name in ("host_familyBound","host_entryValid","host_localCuts",
                         "ORProof.FamilyCost.compute_exact","ORProof.FamilyCost.sound"):
                self.assertIn(name,axioms)
        return report

    def test_recursion_and_nested_loops_on_all_guarded_paths(self):
        for source in (RECURSIVE,NESTED,COMBINED):
            _,program,task,cases = compile_family(source)
            proof = cli.prove(program,task,cases,SPEC["data"],CONTRACT)
            self.assertEqual((proof["optimal"],proof["total"],proof["step_bound"]), ("proved",)*3)
            self.assertEqual(proof["runtime_refinement"],"open")
            self.assertIn("host_matches1",proof["axioms"])
            self.assertIn("host_stack0",proof["axioms"])
            entry = proof["potentials"][0]
            for capacity in range(16):
                case = task.contract.problem.bind(dict(capacity=capacity))
                tree = explore(program,task,case,paths=128)
                self.assertEqual(tree["coverage"],"complete")
                optimum = min(7,capacity//2)
                for e in tree["executions"]:
                    self.assertEqual(e["output"]["point"], dict(x=optimum))
                    self.assertLessEqual(e["counts"]["steps"],entry["constant"]+entry["inputs"]["capacity"]*capacity)
                    k = len(e["actions"])
                    if source == RECURSIVE:
                        self.assertEqual(sum(e["actions"])+k, capacity//2)
                        self.assertEqual(e["counts"]["steps"],5+5*k)
                    elif source == NESTED:
                        self.assertEqual(sum(e["actions"])+k, optimum)
                        self.assertEqual(e["counts"]["steps"],5+5*k+4*optimum)
                    else:
                        self.assertEqual(e["counts"]["steps"],5+8*k+7*optimum)

    def test_wrong_potential_cannot_be_authorized_by_the_solver(self):
        gen,_,_,_ = compile_family(BASE)
        self.audit(gen.generate([32,0,1,4,0]))
        with patch.object(family_cost, "synthesize",return_value=[31,0,1,4,0]):
            self.audit(gen.generate(), "unsolved goals")
        rec,_,_,_ = compile_family(RECURSIVE)
        self.audit(rec.generate([4,3,2,3,0]), "unsolved goals")

    def test_multiple_calls_spend_the_same_parent_balance(self):
        source = RECURSIVE.replace("  if 7 < count","  call extra = Pairs(capacity)\n  if 7 < count")
        g,_,_,_ = compile_family(source)
        report = self.audit(g.generate())
        self.assertGreaterEqual(report[0]["inputs"]["capacity"], 5)
        self.audit(g.generate([6,3,2,3,0]), "unsolved goals")

    def test_unseen_bad_branch_and_unproved_helper_post_are_not_vacuous(self):
        for source in [RECURSIVE.replace("  if 7 < count","  if capacity == 11\n    return x = 0\n  if 7 < count"),
                       RECURSIVE.replace("  ensures 2 * result", "  ensures result <= 3\n  ensures 2 * result")]:
            g,p,t,cases = compile_family(source)
            for case in cases:
                self.assertEqual(explore(p,t,case)["status"], "instance_checked")
            self.audit(g.generate(), "unsolved goals")
        # Even a generous credit cannot override a non-decreasing declared rank.
        bad = NESTED.replace("decreases target - used", "decreases 2")
        g,_,_,_ = compile_family(bad)
        self.audit(g.generate([1000,0,2,90,0,5,2,0]),"unsolved goals")

    def test_equal_exit_different_cost_and_substituted_input_refused(self):
        g,p,t,(_,case) = compile_family(BASE)
        row,enc,b = cli.observe(p,t,case)
        self.assertEqual([x["steps"] for x in row["paths"]],[12,8])
        wrong = deepcopy(b)
        wrong["paths"][0]["account"]["total"]["steps"] -= 1
        for data,tree in [('{"capacity":4}',wrong),('{"capacity":5}',b),('{"capacity":6}',b)]:
            self.audit(g.generate(trials=[(case,enc,data,CONTRACT,tree)]),"ORPROOF_FAMILY_REJECTED")

    def test_signed_minimization_with_a_helper(self):
        spec = deepcopy(SPEC)
        spec["problem"].update(params={"target":"Int"},assumptions=[["<=",-4,"target"],["<=","target",8]],
            decisions={"x":{"type":"Int","domain":[-4,8]}},constraints=[["<=","target","x"]],
            direction="minimize",objective="x")
        spec["analysis"]["computation"]["observations"] = {
            "target":dict(when="start",granularity="whole",provenance="input")}
        spec["data"] = [dict(target=-4),dict(target=8)]
        source = """program v1

procedure Prev(k: Int) -> Int
  requires target < k
  ensures result == k - 1
  return k - 1

algorithm Reduce() implements host
  state v = 8 - 0
  while target < v invariant target <= v invariant v <= 8 decreases v - target
    call w = Prev(v)
    update v = w
  return x = v
"""
        with self.assertRaisesRegex(Diagnostic, "E_TYPE"):
            compile_family(source.replace("8 - 0", "8"),spec)
        _,p,t,cases = compile_family(source,spec)
        proof = cli.prove(p,t,cases,spec["data"],CONTRACT)
        self.assertEqual([row["paths"][0]["point"]["x"] for row in proof["cases"]], [-4,8])

    def test_replay_recomputes_the_bound(self):
        from tests.p7.unweighted import PIN
        raw = (FOLDER/"execution.json").read_text(encoding="utf8")
        report,digest = cli.review(raw,BASE,PIN)
        self.assertEqual(identity(cli.SCHEMA,report),digest)
        report["proof"]["potentials"][0]["constant"] -= 1
        with self.assertRaisesRegex(Diagnostic,"identical cold reconstruction"):
            cli.review(raw,BASE,PIN,saved=report,expected=identity(cli.SCHEMA,report))
