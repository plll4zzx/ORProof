"""Challenge prefix comparisons with arbitrary rivals, signed costs and alternate paths."""
from copy import deepcopy
from itertools import product
import json
from unittest import TestCase

from core.agent_worker import bind
from core.math import Diagnostic, identity
from core.program import explore, lower, run
from formal import kernel
from formal.vector_fold import Generator
from frontends import family_cost as cli
from frontends.program_text import parse
from tests.test_vector_fold import DIR, SCAN, SELECT, VALUES, documents

FIT,SIZES = documents("sizes")
ALLOC,QUOTA = documents("quota")
CLAIM = QUOTA.pop("comparison")


def compile_fold(source,spec,hint=None):
    task,cases = bind(spec)
    program = lower(task.contract.problem,parse(source)[0])
    return Generator(program,task,comparison=hint),program,task,cases


class ComparisonTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT,"build","ORProof.StackRefinement","ORProof.StackPaths",
                    "ORProof.Expected").check_returncode()

    def audit(self, generated, error=None):
        code,names,_ = generated
        status,axs,log = kernel.audited_module(kernel.ROOT,code,names)
        if error:
            self.assertNotEqual(status,"accepted")
            self.assertIn(error,log,log[:450])
            return
        self.assertEqual(status,"accepted",log[:470])
        for name in ("host_directGuarantee","host_directExecution","host_globalComparison",
                     "host_comparisonLaws","ORProof.VectorFold.Model.comparison",
                     "ORProof.VectorFold.Model.execute_iff"):
            self.assertIn(name,axs)

    def test_fractional_ratio_all_choices_and_competing_vectors(self):
        _,p,t,cases = compile_fold(FIT,SIZES)
        result = cli.prove(p,t,cases,SIZES["data"],json.dumps(SIZES["contract"]))
        self.assertEqual(result["comparison"]["amount"],{"rat":[3,2]})
        self.assertEqual(result["comparison"]["equal_columns"],[0])
        self.assertEqual(result["optimal"],"unclaimed")
        self.assertEqual(result["runtime_refinement"],"open")
        self.assertEqual([len(c["paths"]) for c in result["cases"]],[1,2,1])
        self.assertIn("host_directGuarantee",result["axioms"])
        self.assertIn("host_stackGuarantee",result["axioms"])
        self.assertIn("host_sameMachine2",result["axioms"])
        self.assertEqual(result["stack_family"]["inputs"],"all_valid")
        for n in range(5):
            for w in product((0,1,2),repeat=n):
                c = 3*max(w,default=0)
                case = t.contract.problem.bind(dict(n=n,w=w,capacity=c))
                tree = explore(p,t,case)
                self.assertEqual(tree["coverage"],"complete")
                self.assertEqual(len(tree["executions"]),2**w.count(0))
                scores = [sum(u*v for u,v in zip(w,x)) for x in product((0,1),repeat=n)]
                optimum = max(score for score in scores if score<=c)
                for e in tree["executions"]:
                    self.assertEqual(e["status"],"execution_checked")
                    self.assertEqual(e["actions"],e["output"]["point"]["x"])
                    value = sum(a*b for a,b in zip(w,e["actions"]))
                    self.assertLessEqual(2*optimum,3*value)
                    self.assertLessEqual(value,c)
                    self.assertEqual(e["counts"]["steps"],6+3*n)

    def test_tighter_ratio_or_dropped_size_assumption_fails_off_sample(self):
        for weaken_input in (False,True):
            spec = deepcopy(SIZES)
            if weaken_input:
                spec["problem"]["assumptions"] = []
                bad = dict(n=2,w=[1,9],capacity=9)
            else:
                spec["contract"]["guarantees"][0]["amount"] = {"rat":[4,3]}
                bad = dict(n=4,w=[5,5,1,5],capacity=15)
            g,p,t,cases = compile_fold(FIT,spec)
            self.assertTrue(all(explore(p,t,c)["status"]=="instance_checked" for c in cases))
            self.assertEqual(run(p,t,t.contract.problem.bind(bad))["status"],"counterexample")
            self.audit(g.generate(),"unsolved goals")

    def test_additive_gap_and_maximum_default_only_at_zero_length(self):
        spec = deepcopy(SIZES)
        spec["contract"]["guarantees"][0].update(kind="additive",amount={"rat":[1,1]})
        # The default exceeds the limit, even though every nonempty legal maximum is small.
        spec["problem"]["assumptions"] = [["<=",["maximum","i","n",["at","w","i"],9],2]]
        spec["data"] = [dict(n=2,w=[1,2],capacity=2)]
        _,p,t,cases = compile_fold(SCAN,spec)
        proof = cli.prove(p,t,cases,spec["data"],json.dumps(spec["contract"]))
        self.assertEqual(proof["comparison"]["kind"],"additive")
        with self.assertRaisesRegex(Diagnostic,"E_ASSUMPTION"):
            t.contract.problem.bind(dict(n=0,w=[],capacity=0))
        spec["contract"]["guarantees"][0]["amount"] = {"rat":[1,2]}
        g,p,t,cases = compile_fold(SCAN,spec)
        self.assertEqual(run(p,t,cases[0])["status"],"counterexample")
        self.audit(g.generate(),"unsolved goals")

    def test_quota_and_minimization_use_an_actual_feasible_rival(self):
        for minimize in (False,True):
            spec,hint = deepcopy(QUOTA),deepcopy(CLAIM)
            if minimize:
                spec["problem"]["direction"] = "minimize"
                obj = spec["problem"]["objective"]
                obj[3] = ["-",0,obj[3]]
                hint["invariants"] = [["==","own",["-",0,"used0"]],["<=",["-",0,"spent0"],"other"]]
            g,p,t,_ = compile_fold(ALLOC,spec,hint)
            self.audit(g.generate())
            for gains in product((-2,0,1), repeat=3):
                for slots in range(4):
                    case = t.contract.problem.bind(dict(n=3,gain=gains,slots=slots))
                    e = run(p,t,case)
                    costs = [sum(a*b for a,b in zip(x,gains)) for x in product((0,1),repeat=3) if sum(x)<=slots]
                    self.assertEqual(e["exit"]["objective"],(-1 if minimize else 1)*max(costs))
                    self.assertEqual(e["counts"]["steps"],14+max(costs))

    def test_two_distinct_shared_limits(self):
        spec = deepcopy(QUOTA)
        spec["problem"]["params"]["budget"] = "Nat"
        spec["problem"]["constraints"].append(["<=",["sum","j","n",["at","x","j"]],"budget"])
        obs = spec["analysis"]["computation"]["observations"]
        obs["budget"] = dict(obs["n"])
        for row in spec["data"]:
            row.update(budget=1)
        src = ALLOC.replace("  while","  state second = 0\n  while").replace(
            " decreases"," invariant second <= budget invariant second == used decreases").replace(
            "and used < slots","and used < slots and second < budget").replace(
            "plan[i] = 1,","plan[i] = 1, second = second + 1,")
        hint = dict(CLAIM,invariants=CLAIM["invariants"]+[["<=","other","spent1"]])
        self.audit(compile_fold(src,spec,hint)[0].generate())
        self.audit(compile_fold(src,spec,CLAIM)[0].generate(),"unsolved goals")

    def test_proof_hint_cannot_restrict_competitors_or_admit_negative_resources(self):
        for clause in (["<=","spent0",0],["==","own",1]):
            hint = dict(CLAIM,invariants=CLAIM["invariants"]+[clause])
            self.audit(compile_fold(ALLOC,QUOTA,hint)[0].generate(),"unsolved goals")
        with self.assertRaisesRegex(Diagnostic,"E_UNBOUND"):
            compile_fold(ALLOC,QUOTA,dict(CLAIM,invariants=[["==","spent1",0]]))
        # A negative contribution invalidates prefix capacity reasoning even for an
        # always-empty solution and a tautological quality goal.
        spec = deepcopy(QUOTA)
        spec["problem"]["constraints"][0][1][3] = ["-",0,["at","x","h"]]
        spec["problem"]["objective"][3] = 0
        src = ALLOC.replace("0 < gain[i] and used < slots","i < 0")
        g,p,t,cases = compile_fold(src,spec,dict(CLAIM,invariants=[]))
        self.assertTrue(all(run(p,t,c)["status"]=="execution_checked" for c in cases))
        self.audit(g.generate(),"unsolved goals")

    def test_ratio_rejects_negative_feasible_alternative(self):
        spec = deepcopy(VALUES)
        spec["contract"] = deepcopy(SIZES["contract"])
        spec["data"] = [dict(n=2,gain=[0,1])]
        g,p,t,cases = compile_fold(SELECT,spec)
        self.assertEqual(run(p,t,cases[0])["status"],"execution_checked")
        self.audit(g.generate(),"unsolved goals")
        spec["problem"]["params"]["gain"][2] = "Nat"
        self.audit(compile_fold(SELECT,spec)[0].generate())

    def test_forbidden_nonpreferred_branch_and_weakening_theorem(self):
        src = FIT.replace("w[i] == 0","(w[i] == 0 or n == 1)").replace("prefer take","prefer 1 - take")
        g,p,t,cases = compile_fold(src,SIZES)
        self.assertTrue(all(explore(p,t,c)["status"]=="instance_checked" for c in cases))
        unseen = t.contract.problem.bind(dict(n=1,w=[1],capacity=3))
        self.assertEqual(run(p,t,unseen)["status"],"execution_checked")
        self.assertEqual(explore(p,t,unseen)["status"],"counterexample")
        self.audit(g.generate(),"unsolved goals")
        code,names,entry = compile_fold(FIT,SIZES)[0].generate()
        changed = code.replace("2 * other ≤ 3 * own","2 * other ≤ 4 * own",1)
        self.assertNotEqual(changed,code)
        self.audit((changed,names,entry),"ORPROOF_INPUT quality")

    def test_cold_replay_binds_hint_and_quality(self):
        from tests.p7.unweighted import PIN
        raw = (DIR/"quota.json").read_text(encoding="utf8")
        report,_ = cli.review(raw,None,PIN)
        self.assertIn("comparison",report["binding"]["imports"])
        self.assertEqual(report["proof"]["comparison"]["clauses"],2)
        self.assertEqual(report["proof"]["optimal"],"proved")
        report["proof"]["comparison"]["amount"] = 9
        with self.assertRaisesRegex(Diagnostic,"identical cold reconstruction"):
            cli.review(raw,None,PIN,saved=report,expected=identity(cli.SCHEMA,report))
