"""Host-bound edits, finite-loop proofs and adversarial replay."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.math import Diagnostic
from core.synthesis.separation import search
from formal import kernel
from formal.separation import _module, prove
from frontends.separation import main
from library.allocation.fixed import project

D = Path(__file__).resolve().parents[1]/"examples/semantics"
HOST = (D/"expanded.json").read_bytes()


def fixture(direction, sense, thresholds):
    data = json.loads(HOST)
    data.update(direction=direction, variables=[dict(name="x",lo=-2,hi=3)],
                objective=[1], constant=-2, scenarios=[
                    dict(name=f"s{i}",rows=[dict(rule="line",coefficients=[1],sense=sense,rhs=b)])
                    for i,b in enumerate(thresholds)])
    return json.dumps(data).encode()


class ScenarioSearch(TestCase):
    def test_original_domain_and_accounting(self):
        report = search(HOST)
        old,new = report["steps"]
        self.assertEqual(old["best"],dict(point=[5,0],value=15))
        self.assertEqual(old["violations"],[dict(scenario="d12",rule="demand",lhs=10,sense="ge",rhs=12)])
        self.assertEqual(old["bound"],dict(kind="lower",value=15))
        self.assertEqual(new["bound"],dict(kind="lower",value=18))
        self.assertEqual(new["best"],dict(point=[6,0],value=18))
        self.assertEqual(new["active"],["d12","d10"])
        self.assertEqual(report["work"],dict(objectives=123,new_rows=212,separation_rows=4,
                                              row_checks=216,solves=2,revisions=1,checks=2))
        self.assertEqual(report["reference"]["row_checks"],242)
        self.assertEqual(report["reference"]["feasible"],80)
        self.assertEqual(report["reference"]["best"],report["answer"])
        self.assertEqual(search(HOST,seed=["d12"])["work"]["revisions"],0)
        self.assertEqual(search(HOST,cap=14)["work"]["revisions"],0)

    def test_authority(self):
        action = search(HOST,budget=0)["steps"][0]["allowed"][0]
        for patch in [dict(kind="delete_scenario"),dict(parent="old"),dict(scenario="d10"),
                      dict(cap=21),dict(direction="maximize"),dict(scenario="invented")]:
            with self.subTest(patch=patch), self.assertRaisesRegex(Diagnostic,"E_AUTHORITY"):
                search(HOST,actions=[dict(action,**patch)])
        for invalid in [dict(actions=[action],cap=18),dict(actions=[action,action],budget=2),
                        dict(actions=[action],budget=0),dict(seed=["d10","d10"]),dict(seed=[]),
                        dict(seed=["invented"]),dict(cap=True),dict(budget=-1),dict(budget=True)]:
            with self.subTest(invalid=invalid), self.assertRaisesRegex(Diagnostic,"E_AUTHORITY"):
                search(HOST,**invalid)
        with self.assertRaises(Diagnostic):
            search(HOST+b" ",actions=[action])
        with self.assertRaises(Diagnostic):
            search(project("BC"),cap=0)
        with self.assertRaises(Diagnostic):
            search((D/"knapsack.json").read_bytes(),cap=10)

    def test_all_orders_against_integer_oracle(self):
        for direction,sense in [("minimize","ge"),("maximize","le")]:
            for thresholds in product((-3,-1,1,4),repeat=3):
                r = search(fixture(direction,sense,thresholds))
                xs = [x for x in range(-2,4) if all(x>=v if sense=="ge" else x<=v for v in thresholds)]
                if xs:
                    x = min(xs) if direction=="minimize" else max(xs)
                    self.assertEqual(r["answer"],dict(point=[x],value=x-2))
                else:
                    self.assertEqual(r["status"],"infeasible")
                self.assertLessEqual(r["work"]["solves"],3)
                for state in r["steps"]:
                    self.assertTrue(set(a["scenario"] for a in state["allowed"]).isdisjoint(state["active"]))

    def test_agent_alternative(self):
        raw = fixture("minimize","ge",[-2,0,2])
        initial = search(raw,budget=0)
        self.assertEqual(initial["status"],"open")
        self.assertIsNone(initial["reference"])
        self.assertIsNone(initial["answer"])
        self.assertEqual(search(raw,budget=1)["status"],"open")
        choices = initial["steps"][0]["allowed"]
        alt = search(raw,actions=choices[1:],budget=1)
        self.assertEqual(alt["steps"][0]["origin"],"agent")
        self.assertEqual(alt["status"],"optimal")
        self.assertEqual(alt["answer"],search(raw)["answer"])
        self.assertEqual(alt["work"]["solves"],2)
        self.assertEqual(search(raw)["work"]["solves"],3)
        with self.assertRaisesRegex(Diagnostic,"E_AUTHORITY"):
            search(raw,actions=choices)

    def test_empty_host_extension(self):
        raw = fixture("minimize","ge",[4,-2])
        result = search(raw)
        self.assertEqual(result["status"],"infeasible")
        self.assertEqual(result["work"]["checks"],0)
        self.assertEqual(result["steps"][0]["active"],["s0"])


class ScenarioProofs(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = prove(HOST,cap=18)

    def test_transfer_and_limit(self):
        self.assertEqual(self.report["status"],"optimal")
        for name in ["ORProof.Separation.finite_total","allChoices","bound0","bound1",
                     "solve0","solve1","cut0_0","conclusion","limitMet"]:
            self.assertIn(name,self.report["proof"]["axioms"])
        conflict = prove(HOST,cap=15)
        self.assertEqual(conflict["status"],"conflict")
        self.assertIsNone(conflict["answer"])
        self.assertEqual(conflict["proof"]["conclusion"],"limitConflict")
        self.assertNotIn("conclusion",conflict["proof"]["axioms"])

    def test_open_and_replay(self):
        saved = prove(HOST,budget=0)
        self.assertFalse(saved["proof"]["conclusion"])
        self.assertIn("bound0",saved["proof"]["axioms"])
        self.assertEqual(prove(HOST,budget=0,replay=saved),saved)
        bad = deepcopy(saved)
        bad["steps"][0]["violations"].clear()
        with self.assertRaisesRegex(Diagnostic,"/replay"):
            prove(HOST,budget=0,replay=bad)

    def test_maximum(self):
        raw = fixture("maximize","le",[3,1,-1])
        choices = search(raw,budget=0)["steps"][0]["allowed"]
        r = prove(raw,actions=[choices[1]])
        self.assertEqual(r["answer"],dict(point=[-1],value=-3))
        self.assertEqual(r["steps"][0]["bound"],dict(kind="upper",value=1))
        self.assertEqual(r["proof"]["checked_solves"],2)
        self.assertIn("cut0_1",r["proof"]["axioms"])

    def test_hostile_trace(self):
        # Bypass host-side checks and attack the mathematical certificate itself.
        bad = deepcopy(self.report)
        bad["steps"][0]["best"]["point"] = [6,0]
        text,names = _module(HOST,bad)
        status,_,log = kernel.check_module(kernel.ROOT,text,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("error",log)
        bad = deepcopy(self.report)
        bad["steps"][0]["allowed"][0]["scenario"] = "d10"
        text,names = _module(HOST,bad)
        status,_,log = kernel.check_module(kernel.ROOT,text,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("error",log)

    def test_allocation(self):
        for pair,expected,count,changes in [("AB","infeasible",0,1),("BC","feasible",1,0)]:
            stdout = StringIO()
            with redirect_stdout(stdout):
                self.assertEqual(main(["--allocation",*pair]),0)
            record = json.loads(stdout.getvalue())
            self.assertEqual(record["status"],expected)
            self.assertEqual(record["projection"]["common"],count)
            self.assertEqual(record["trace"]["work"]["revisions"],changes)
            self.assertEqual(record["trace"]["proof"]["conclusion"],"conclusion")

    def test_agent_cli(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)/"actions.json"
            task = str(D/"expanded.json")
            out = StringIO()
            with redirect_stdout(out):
                self.assertEqual(main([task,"--budget","0"]),2)
            path.write_text(json.dumps(json.loads(out.getvalue())["steps"][0]["allowed"]), encoding="utf8")
            out = StringIO()
            with redirect_stdout(out):
                self.assertEqual(main([task,"--actions",str(path)]),0)
            self.assertEqual(json.loads(out.getvalue())["steps"][0]["origin"],"agent")
