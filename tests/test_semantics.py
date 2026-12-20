"""Independent acceptance cases for fixed decisions and translation failures."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from unittest import TestCase

from core.math import Diagnostic
from core.semantics import inspect, lower, read, reify
from formal import kernel
from formal.semantics import certify, generate
from frontends.semantics import main
from library.allocation.fixed import crosscheck, project

D = Path(__file__).resolve().parents[1]/"examples/semantics"
BASE = (D/"production.json").read_bytes()
EXPANDED = (D/"expanded.json").read_bytes()
PACK = (D/"knapsack.json").read_bytes()


def encode(value):
    return json.dumps(value, separators=(",",":")).encode()


class TranslationTests(TestCase):
    def test_envelope(self):
        data = read(BASE)
        for patch in [dict(coverage="partial"),dict(quantifier="forall_exists"),
                      dict(variables=[dict(name="x",lo=0,hi=4096)]),
                      dict(constant=True), dict(constant=1.0), dict(unknown=0),
                      dict(objective=[1]),dict(unit=""),dict(scenarios=[]),
                      dict(scenarios=data["scenarios"]*2),dict(guarantee="approx")]:
            with self.subTest(patch=patch), self.assertRaises(Diagnostic):
                lower(encode(dict(data,**patch)))
        for raw in (b'{"a":1,"a":2}', b'[]', b'\xff', b' '*65537):
            with self.assertRaises(Diagnostic):
                lower(raw)

    def test_domain_and_cost(self):
        data = read(BASE)
        for patch in [dict(variables=[dict(v,hi=9) for v in data["variables"]]),
                      dict(unit="kg"),dict(direction="maximize"),dict(guarantee="feasible"),
                      dict(objective=[5,3]),dict(constant=1)]:
            with self.subTest(patch=patch), self.assertRaises(Diagnostic):
                inspect(BASE,lower(encode(dict(data,**patch))))
        data["scenarios"][0]["rows"][0]["sense"] = "le"
        with self.assertRaisesRegex(Diagnostic,"E_WITNESS"):
            inspect(BASE,lower(encode(data)))
        data.update(constant=-4, objective=[-3,1])
        data["variables"][0].update(lo=-1,hi=-1)
        raw = encode(data)
        self.assertEqual(reify(lower(raw)),data)
        self.assertEqual(inspect(raw,lower(raw))["best"],dict(point=[-1,0],value=-1))

    def test_omissions(self):
        with self.assertRaises(Diagnostic) as caught:
            inspect(EXPANDED,lower(BASE))
        self.assertEqual(caught.exception.code,"E_WITNESS")
        self.assertEqual(caught.exception.expected,dict(point=dict(x=5,y=0),objective=15,
            failed=[dict(scenario="d12",rule="demand",lhs=10,sense="ge",rhs=12)]))
        # Deleting the weaker scenario cannot be detected from the feasible set.
        data = read(EXPANDED)
        data["scenarios"].pop(0)
        with self.assertRaisesRegex(Diagnostic,"E_PROVENANCE"):
            inspect(EXPANDED,lower(encode(data)))
        raw = project("BC")
        data = read(raw)
        data["scenarios"][0]["rows"].pop()  # BR04 follows from BR03
        with self.assertRaisesRegex(Diagnostic,"E_PROVENANCE"):
            inspect(raw,lower(encode(data)))

    def test_refuse_upgrade(self):
        output = StringIO()
        with redirect_stdout(output):
            self.assertEqual(main([str(D/"production.json"),"--require-proved-translation"]),1)
        self.assertEqual(json.loads(output.getvalue())["diagnostic"]["code"],"E_TRUST")
        with self.assertRaises(Diagnostic):
            certify(encode(dict(read(EXPANDED),constant=1)), prior=BASE)
        with self.assertRaises(Diagnostic):
            certify(BASE,prior=EXPANDED)
        with self.assertRaises(Diagnostic):
            project("AA")


class KernelCorrespondence(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = certify(BASE)

    def test_bound_invalidation(self):
        report = certify(EXPANDED,prior=BASE)
        self.assertEqual(self.original["result"],dict(points=121,feasible=91,by_scenario={"d10":91},
                                                      best=dict(point=[5,0],value=15)))
        self.assertEqual(report["result"]["feasible"],80)
        self.assertEqual(report["result"]["best"],dict(point=[6,0],value=18))
        self.assertEqual(report["transfer"]["lower"],15)
        self.assertFalse(report["transfer"]["feasible"])
        self.assertFalse(report["transfer"]["closes"])
        self.assertEqual(report["transfer"]["violations"][0]["scenario"],"d12")
        self.assertEqual(report["clauses"][1]["path"],"/constraints/1")
        for name in ("meaningNow","requestedNow","sameOld","retained"):
            self.assertIn(name,report["axioms"])
        self.assertEqual(report["trust"]["runtime"],"open")

    def test_maximum_and_replay(self):
        report = certify(PACK)
        self.assertEqual(report["result"]["best"],dict(point=[1,1,0,1,0],value=15))
        self.assertEqual(report["result"]["feasible"],14)
        self.assertEqual(certify(PACK,replay=report),report)
        with self.assertRaisesRegex(Diagnostic,"/replay"):
            certify(BASE+b" ",replay=self.original)
        with self.assertRaisesRegex(Diagnostic,"/replay"):
            certify(BASE,replay=dict(self.original,libraries={}))

    def test_independent_kernel(self):
        # Deliberately bypass inspect: a valid optimum of a weaker model must fail.
        ir = lower(BASE)
        best = self.original["result"]["best"]
        text, names, _ = generate(EXPANDED,ir,best)
        status, _, log = kernel.check_module(kernel.ROOT,text,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("error",log)
        text, names, _ = generate(BASE,ir,best)
        for line in ("theorem proposalNow : True := by trivial",
                     "theorem proposalNow : Possible compiledNow [5,0] := witness _ _ "
                     "(by decide +kernel) (by decide +kernel) (by decide +kernel)"):
            bad = "\n".join(line if l.startswith("theorem proposalNow") else l for l in text.splitlines())
            status, _, log = kernel.check_module(kernel.ROOT,bad,names)
            self.assertNotEqual(status,"accepted")
            self.assertIn("type mismatch",log)

    def test_shared_decision(self):
        for names, single, common in [("AB",{"A":2,"B":1},0),("BC",{"B":1,"C":3},1)]:
            raw = project(names)
            check = crosscheck(names,raw)
            receipt = certify(raw)
            self.assertEqual(receipt["result"]["by_scenario"],single)
            self.assertEqual(check["original_points"],1000)
            self.assertEqual(check["individual"],single)
            self.assertEqual(check["common"],common)
            self.assertEqual(check["release"],"withheld")
            self.assertEqual(receipt["status"],"instance_feasible" if common else "instance_infeasible")
            self.assertEqual(check["point"],[2,0,0,0,0,2,0,0,0,2,0,0] if common else None)
