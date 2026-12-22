"""Same-center transfer, deletion, changed tie order and paid scan prefixes."""
from copy import deepcopy
from itertools import permutations, product
import json
from pathlib import Path
import tempfile
from unittest import TestCase

from core.math import Diagnostic
from formal import family_parts, kernel, neighborhood
from frontends import neighborhood_revisions as cli
from library.two_opt import tour_problem
from tests.test_two_opt import TOUR, START, price

TASK, PLAN = [(kernel.ROOT.parent/"examples/search"/f"{name}.json").read_text(encoding="utf8")
              for name in ("two_opt","neighborhood-edits")]
DIST = list(dict(TOUR.parameters)["d"])


def generate(policy, result):
    return neighborhood.generate(DIST,START["t"],policy,result,family_parts.Partition())


class NeighborhoodRevisions(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT,"build","ORProof.Neighborhood","ORProof.Audit","ORProof.Expected").check_returncode()
        cls.chain = cli.inputs(TASK,PLAN)[4]
        cls.runs = [cli.execute(TOUR,START,**p) for p in cls.chain]

    def test_prefixes_and_order_invalidate_different_obligations(self):
        with tempfile.TemporaryDirectory(dir=kernel.ROOT/".lake") as folder:
            result, changes = cli.collect(TASK,PLAN,"trial",Path(folder))
        cold,_ = cli.collect(TASK,PLAN,"trial",None)
        self.assertEqual(result,cold)
        self.assertEqual([v["run"] for v in result["revisions"]],self.runs)
        self.assertEqual([r["used"] for r in self.runs],[5,7,15,15,8,1])
        self.assertEqual([r["original_local"] for r in self.runs],["open","open","proved","proved","open","refuted"])
        self.assertEqual([r["frames"][0]["chosen"] for r in self.runs],[[1,2]]*3+[[2,4],[1,2],None])
        for i in (1,2):
            self.assertIn("host_prefix1",changes[i]["reused"])
            self.assertIn("host_checkedRun",changes[i]["rechecked"])
        for i in (3,4):
            self.assertIn("host_initial",changes[i]["reused"])
            self.assertIn("host_roundPrice",changes[i]["rechecked"])
            self.assertIn("host_allBudgets",changes[i]["rechecked"])
            self.assertNotIn("host_prefix1",changes[i]["reused"])
        self.assertIn("host_originalLocal",changes[4]["removed"])
        self.assertIn("host_prefix1",changes[5]["removed"])
        self.assertIn("host_refuted",changes[5]["added"])

    def test_removed_only_improvement_does_not_close_original(self):
        row = self.runs[4]
        self.assertEqual(row["revised_local"],"proved")
        self.assertEqual(row["pending"],[[3,4]])
        center = row["frames"][-1]["center"]
        self.assertEqual(price(DIST,center),35)
        self.assertEqual(price(DIST,center[:3]+center[3:][::-1]),34)
        code,names = generate(self.chain[4],row)
        self.assertNotIn("originalLocal",names)
        extra = """
theorem omitted : ¬localMin metric 5 observed.point := by
  unfold localMin allowed
  decide +kernel
run_cmd ORProof.audit `omitted
"""
        status,_,log = kernel.audited_module(kernel.ROOT,code+extra,names+["omitted"])
        self.assertEqual(status,"accepted",log[-600:])

    def test_empty_order_zero_budget_and_empty_original(self):
        for n in (1,3,5):
            d = [0]*(n*n)
            start = dict(t=list(range(n)))
            ins = tour_problem(n).bind(dict(d=d))
            policy = dict(order=[],budget=0)
            row = cli.execute(ins,start,**policy)
            self.assertTrue(row["closed"])
            self.assertEqual(row["used"],0)
            self.assertEqual(row["original_local"],"open" if n==5 else "proved")
            code,names = neighborhood.generate(d,start["t"],policy,row,family_parts.Partition())
            status,_,log = kernel.audited_module(kernel.ROOT,code,names)
            self.assertEqual(status,"accepted",log[-600:])

    def test_illegal_edits_and_changed_input(self):
        for bad in ([[1,2],[1,2]],[[True,2]],[[1,4]],[[0,1]],[[1,5]],None):
            with self.subTest(order=bad), self.assertRaisesRegex(Diagnostic,"E_ACTION"):
                cli.policies(5,1,[dict(order=bad,budget=2)])
        for budget in (True,1.0,-1,100001):
            with self.assertRaisesRegex(Diagnostic,"E_BUDGET"):
                cli.policies(5,budget,[dict(order=[],budget=2)])
        with self.assertRaisesRegex(Diagnostic,"E_ACTION"):
            cli.policies(5,1,[dict(order=[],budget=1),dict(order=[[1,2]],budget=1)])
        with self.assertRaisesRegex(Diagnostic,"E_VERSION"):
            cli.policies(5,5,[self.chain[0]])
        changed = json.loads(PLAN)
        changed["imports"]["instance"]["sha256"] = "0"*64
        with self.assertRaisesRegex(Diagnostic,"E_VERSION"):
            cli.inputs(TASK,json.dumps(changed))

    def test_lean_rejects_wrong_center_price_prefix_charge_and_scope(self):
        for i,change in [
            (1,lambda r: r["frames"][-1]["center"].reverse()),
            (1,lambda r: r["frames"][0]["prices"][-1].__setitem__(1,39)),
            (1,lambda r: r["frames"][-1]["prices"].reverse()),
            (1,lambda r: r.update(used=6)),
            (4,lambda r: r.update(pending=[])),
            (5,lambda r: r.update(witness=None)),
            (2,lambda r: r["frames"][0].update(chosen=[2,4])),
        ]:
            altered = deepcopy(self.runs[i])
            change(altered)
            self.assertNotEqual(altered,self.runs[i])
            code,names = generate(self.chain[i],altered)
            with self.subTest(i=i,change=change):
                self.assertNotEqual(kernel.audited_module(kernel.ROOT,code,names)[0],"accepted")

    def test_all_small_directed_orders_against_full_route_pricing(self):
        # Enumerate all action lists and tie orders without the neighborhood adapter.
        n = 4
        d = [0,8,1,4, 2,0,7,5, 6,1,0,3, 3,2,8,0]
        ins = tour_problem(n).bind(dict(d=d))
        moves = [[1,2],[2,3]]
        for tail, width in product(permutations(range(1,n)),range(3)):
            for order,budget in product(permutations(moves,width),range(7)):
                route = [0,*tail]
                run = cli.execute(ins,dict(t=route),list(order),budget)
                left = budget
                for frame in run["frames"]:
                    self.assertEqual(frame["center"],route)
                    total = price(d,route)
                    def move(a):
                        i,j = a
                        return route[:i]+route[i:j+1][::-1]+route[j+1:]
                    rows = [[a,price(d,move(a))] for a in order[:left]]
                    self.assertEqual(rows,frame["prices"])
                    left -= len(rows)
                    best = min(rows,key=lambda row:row[1],default=None)
                    a = best[0] if best and best[1]<total else None
                    self.assertEqual(frame["chosen"],a if len(rows)==width else None)
                    if frame["chosen"]:
                        route = move(a)
                self.assertEqual(run["used"],budget-left)
                self.assertEqual(run["closed"],len(rows)==width)
                self.assertEqual(run["witness"],a)
                self.assertEqual(run["pending"],[a for a in moves if a not in [x for x,_ in rows]])
