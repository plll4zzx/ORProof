"""Cross-check variable-length family proofs independently of the generated induction."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from unittest import TestCase

from core.agent_worker import bind
from core.analysis import assess_point, class_lower
from core.math import Diagnostic, identity
from core.program import explore, lower, run
from formal import kernel, vector_fold
from frontends import family_cost
from frontends.program_text import parse

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT/"examples/program/obligations"


def documents(name):
    refs = json.loads((DIR/(name+".json")).read_bytes())["imports"]
    docs = {k:(ROOT/v["path"]).read_text(encoding="utf8") for k,v in refs.items()}
    return docs.pop("program"),{k:json.loads(v) for k,v in docs.items()}


SCAN, PACK = documents("scan")
SELECT, VALUES = documents("select")


def compile_task(source,spec):
    task,cases = bind(spec)
    program = lower(task.contract.problem,parse(source)[0])
    return vector_fold.Generator(program,task),program,task,cases


class FoldTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT,"build","ORProof.StackRefinement","ORProof.StackPaths",
                    "ORProof.Expected").check_returncode()

    def audit(self, generated, error=None):
        code,names,_ = generated
        status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
        if error:
            self.assertNotEqual(status,"accepted")
            self.assertIn(error,log,log[:430])
        else:
            self.assertEqual(status,"accepted",log[:430])
            for key in ("host_prefixLaws","host_familyBound","host_decisionBound","ORProof.VectorFold.Model.write",
                        "ORProof.VectorFold.Model.sound","host_directExecution","host_stackFamily","host_stackGuarantee"):
                self.assertIn(key,axioms)

    def test_feasibility_is_not_a_quality_comparison(self):
        _,p,t,(_,case) = compile_task(SCAN,PACK)
        info = t.describe()
        self.assertEqual(info["reference"]["kind"],"feasibility")
        self.assertIsNone(info["violation"])
        self.assertIsNone(info["comparison"])
        self.assertNotIn("quality",[g["kind"] for g in p.bind(t).goals()])
        report = run(p,t,case)
        self.assertNotIn("violation",report)
        self.assertEqual(report["output"]["point"],{"x":[1,0,1]})
        self.assertEqual(report["status"],"execution_checked")
        point = assess_point(t,case,report["output"]["point"])
        self.assertEqual(point["status"],"satisfied")
        self.assertIsNone(point["comparison"]["benchmark"])
        self.assertLess(point["objective"],point["comparison"]["optimum"])
        bad = assess_point(t,case,{"x":[1,1,1]})
        self.assertEqual(bad["status"],"infeasible_decision")
        with self.assertRaisesRegex(Diagnostic,"E_CLASS_SCOPE"):
            class_lower(t,case)
        optimum = deepcopy(PACK)
        optimum["contract"] = VALUES["contract"]
        g,p,t,(_,case) = compile_task(SCAN,optimum)
        self.assertEqual(run(p,t,case)["status"],"counterexample")
        self.audit(g.generate(),"unsolved goals")

    def test_two_resource_columns_and_parallel_updates(self):
        data = deepcopy(PACK)
        model = data["problem"]
        model["params"].update(space="Nat",volume=["Vec","n","Nat"])
        model["constraints"].append(["<=",["sum","j","n",["*",["at","volume","j"],["at","x","j"]]],"space"])
        obs = data["analysis"]["computation"]["observations"]
        for name in ("space","volume"):
            obs[name] = dict(obs["w"])
        data["data"] = [dict(n=3,w=[0,1,1],volume=[2,3,1],v=[1,2,3],space=4,capacity=3)]
        source = SCAN.replace("  while","  state volumeUsed = 0\n  while").replace(
            " decreases"," invariant volumeUsed <= space decreases").replace(
            "if used","if volumeUsed + volume[i] <= space and used").replace(
            "chosen[i] = 1,","chosen[i] = 1, volumeUsed = volumeUsed + volume[i],")
        _,p,t,cases = compile_task(source,data)
        proof = family_cost.prove(p,t,cases,data["data"],json.dumps(data["contract"]))
        self.assertEqual(proof["cases"][0]["paths"][0]["point"],{"x":[1,0,1]})
        self.assertEqual(proof["optimal"],"unclaimed")
        self.assertEqual(proof["cases"][0]["bound"],19)
        bad = source.replace("volumeUsed = volumeUsed + volume[i]","volumeUsed = volumeUsed")
        self.audit(compile_task(bad,data)[0].generate(),"unsolved goals")

    def test_all_tied_actions_and_signed_minimization(self):
        for minimize in (False,True):
            spec = deepcopy(VALUES)
            source = SELECT
            if minimize:
                spec["problem"]["direction"] = "minimize"
                source = SELECT.replace("0 <= gain[i]","gain[i] <= 0",1).replace(
                    "take == 0 and gain[i] <= 0","take == 0 and 0 <= gain[i]")
            g,p,t,_ = compile_task(source,spec)
            self.audit(g.generate())
            for n in range(4):
                for values in product((-1,0,1),repeat=n):
                    case = t.contract.problem.bind(dict(n=n,gain=values))
                    tree = explore(p,t,case,paths=32)
                    self.assertEqual(tree["coverage"],"complete")
                    costs = {x:sum(a*b for a,b in zip(values,x)) for x in product((0,1),repeat=n)}
                    best = (min if minimize else max)(costs.values())
                    expected = {x for x,y in costs.items() if y==best}
                    runs = tree["executions"]
                    self.assertEqual({tuple(e["output"]["point"]["x"]) for e in runs},expected)
                    self.assertEqual(len(runs),len(expected))
                    for e in runs:
                        self.assertEqual(e["actions"],e["output"]["point"]["x"])
                        self.assertEqual(e["counts"]["steps"],5+3*n)

    def test_hidden_wrong_action_or_output_refuted_on_family(self):
        for program,spec in ((SCAN.replace("chosen[i] = 1","chosen[i] = 0"),PACK),
                             (SELECT.replace("gain[i] <= 0","(gain[i] <= 0 or n == 9)"),VALUES),
                             (SELECT.replace("prefer take","and n < 5 prefer take"),VALUES)):
            g,p,t,cases = compile_task(program,spec)
            for case in cases:
                self.assertEqual(explore(p,t,case)["status"],"instance_checked")
            self.audit(g.generate(),"unsolved goals")

    def test_invalid_access_and_missing_progress(self):
        for source in (SCAN.replace("chosen[i]","chosen[0]"),SCAN.replace("w[i]","w[i + 1]"),
                       SCAN.replace("i + 1","i + 2"),SCAN.replace("decreases n - i","decreases n"),
                       SCAN.replace("used + w[i]","used + chosen[i]")):
            with self.assertRaisesRegex(Diagnostic,"E_ENCODING"):
                compile_task(source,PACK)[0].generate()

    def test_input_binding_and_forged_budget(self):
        g,p,t,(_,case) = compile_task(SCAN,PACK)
        _,enc,tree = family_cost.observe(p,t,case)
        changed = dict(PACK["data"][1],v=[-2,1,8])
        self.audit(g.generate(trials=[(case,enc,json.dumps(changed),json.dumps(PACK["contract"]),tree)]),
                   "ORPROOF_VECTOR_REJECTED")
        code,names,entry = g.generate()
        short = code.replace("perItem := 3","perItem := 2")
        self.assertNotEqual(code,short)
        self.audit((short,names,entry),"unsolved goals")

    def test_vector_replay_is_bound_to_family_and_quantifier(self):
        from tests.p7.unweighted import PIN
        raw = (DIR/"select.json").read_text(encoding="utf8")
        report,key = family_cost.review(raw,None,PIN)
        proof = report["proof"]
        self.assertEqual(identity(family_cost.SCHEMA,report),key)
        self.assertEqual(proof["optimal"],"proved")
        self.assertIn("host_matches1",proof["axioms"])
        self.assertEqual([len(row["paths"]) for row in proof["cases"]],[1,2])
        self.assertEqual(proof["scope"],"lifted_vector_fold")
        self.assertEqual(proof["runtime_refinement"],"open")
        self.assertEqual(proof["stack_family"]["termination"],"closed")
        self.assertEqual(proof["stack_family"]["equivalence"],"answers_and_event_lengths")
        proof["actions"] = "fixed"
        with self.assertRaisesRegex(Diagnostic,"identical cold reconstruction"):
            family_cost.review(raw,None,PIN,saved=report,expected=identity(family_cost.SCHEMA,report))
