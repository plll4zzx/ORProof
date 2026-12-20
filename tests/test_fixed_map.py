"""Affine substitution, direction-sensitive proof transfer, and raw replay."""
from contextlib import redirect_stdout
from copy import deepcopy
from importlib.util import find_spec
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from core.math import Diagnostic
from core.semantics import lower
from core.transforms.fixed import check, derive
from formal import kernel
from formal.fixed_map import _module, certify
from frontends.fixed_map import main

D = Path(__file__).resolve().parents[1]/"examples/semantics"
HOST = (D/"expanded.json").read_bytes()
EXACT = (D/"complement.json").read_bytes()
RELAX = (D/"relax.json").read_bytes()


def change(raw, **updates):
    return json.dumps(dict(json.loads(raw),**updates)).encode()


def tiny(**changes):
    case = dict(variables=[dict(name="a",lo=-2,hi=3)],direction="maximize",
                scenarios=[dict(name="only",rows=[
                    dict(rule="cap",coefficients=[1],sense="le",rhs=2),
                    dict(rule="floor",coefficients=[1],sense="ge",rhs=0)])],
                objective=[6], constant=-7)
    case.update(changes)
    t = change(HOST,**case)
    p = change(EXACT,variables=[dict(name="b",lo=0,hi=5)],
               encode=[dict(coefficients=[1],offset=2)],decode=[dict(coefficients=[1],offset=-2)],
               direction="minimize",scale=3,offset=19)
    return t,p


class FixedMap(TestCase):
    def test_generate_exact_and_relaxed(self):
        r = check(HOST, EXACT,goal="optimal",project=dict(x=10,y=10))
        self.assertEqual(r["target"]["objective"],[-5,3])
        self.assertEqual(r["target"]["constant"],0)
        self.assertEqual(r["target"]["scenarios"][1]["rows"][0],
                         dict(coefficients=[1,-2],rule="demand",sense="ge",rhs=-8))
        self.assertEqual(r["transfer"]["links"][0]["checked"],dict(forward=80,recovery=80))
        self.assertEqual(r["reference"]["projection"]["image"],[10,0])
        self.assertEqual(r["reference"]["projection"]["target_cost"],-50)
        self.assertEqual(r["transfer"]["point"],dict(x=6,y=0))
        self.assertEqual(r["transfer"]["bounds"],dict(lower=18,upper=18))
        self.assertEqual(r["terminal"],dict(point=[0,4],value=12))
        with self.assertRaisesRegex(Diagnostic,"E_FEASIBILITY"):
            check(HOST,EXACT,project=dict(x=5,y=0))
        weak = check(HOST, RELAX,goal="lower")
        self.assertEqual(weak["clauses"][1]["treatment"],"relaxed")
        self.assertIsNone(weak["clauses"][1]["target"])
        self.assertEqual(weak["transfer"]["bounds"],dict(lower=15,upper=None))
        self.assertIsNone(weak["transfer"]["point"])
        self.assertEqual(weak["refused"]["attempt"],[5,0])
        self.assertEqual(weak["refused"]["violated"][0]["scenario"],"d12")
        for goal in ["upper","feasible","optimal"]:
            with self.assertRaisesRegex(Diagnostic,"E_TRANSFER"):
                check(HOST,RELAX,goal=goal)

    def test_redundant_rule_does_not_create_recovery(self):
        # Dropping d10 leaves exactly the same feasible set as the original.
        plan = change(EXACT,dropped=[["d10","demand"]])
        r = check(HOST,plan)
        self.assertEqual(r["transfer"]["bounds"],dict(lower=18,upper=None))
        self.assertEqual(r["refused"]["violated"],[])
        self.assertIsNone(r["transfer"]["point"])
        with self.assertRaisesRegex(Diagnostic,"E_TRANSFER"):
            check(HOST,plan,goal="optimal")

    def test_untrusted_map(self):
        for patch_data,code in [
            (dict(offset=0),"E_COST"),(dict(offset=True),"E_COST"),(dict(scale=2),"E_COST"),
            (dict(scale=0),"E_SIGN"),(dict(scale=True),"E_SIGN"),(dict(dropped=[["missing","rule"]]),"E_SCOPE"),
            (dict(dropped=[["d10","demand"]]*2),"E_SCOPE"),(dict(dropped=[["d12","demand"],["d10","demand"]]),"E_SCOPE"),
            (dict(encode=[]),"E_DIMENSION"),(dict(decode=[1,2]),"E_TYPE"),(dict(extra=1),"E_UNKNOWN")]:
            with self.subTest(error=code), self.assertRaisesRegex(Diagnostic,code):
                check(HOST,change(EXACT,**patch_data))
        broken = json.loads(EXACT)
        broken["encode"][1]["offset"] = 9
        with self.assertRaisesRegex(Diagnostic,"E_RELATION"):
            check(HOST,json.dumps(broken).encode())
        with self.assertRaisesRegex(Diagnostic,"E_COST"):
            check(change(HOST,constant=11),EXACT)
        self.assertEqual(check(change(HOST,constant=11),change(EXACT,offset=41))["transfer"]["objective"],29)

    def test_candidate_comparison(self):
        target = derive(HOST,EXACT)[1]
        for patch_data in [dict(constant=1),dict(direction="minimize"),dict(unit="piece"),
                           dict(objective=[3,-5]),dict(guarantee="feasible"),
                           dict(scenarios=json.loads(target)["scenarios"][1:])]:
            with self.subTest(data=patch_data), self.assertRaisesRegex(Diagnostic,"E_TRANSLATION"):
                check(HOST,EXACT,candidate=change(target,**patch_data))
        with self.assertRaisesRegex(Diagnostic,"E_CORRESPONDENCE"):
            check(HOST,EXACT,candidate=change(target,quantifier="per_scenario"))

    def test_multiple_encodings(self):
        t,p = tiny()
        plan = json.loads(p)
        plan["variables"].append(dict(name="extra",lo=0,hi=1))
        plan["encode"].append(dict(coefficients=[0],offset=0))
        plan["decode"][0]["coefficients"].append(0)
        r = check(t,json.dumps(plan).encode())
        self.assertEqual(r["transfer"]["links"][0]["checked"],dict(forward=3,recovery=6))
        self.assertEqual(r["transfer"]["point"],{"a":2})
        self.assertEqual(r["transfer"]["objective"],5)

    def test_numeric_recovery(self):
        from core.backends import RAW, scope
        from core.backends.model import prepare
        q = lower(derive(HOST,EXACT)[1])
        observation = dict(schema=RAW,scope=scope(prepare(q.instance),q.unit),
                           backend=dict(name="fixture",version="1"),status="optimal",
                           precision="exact",tolerance=dict(rat=[1,50]),scale=1,
                           values=[0,dict(rat=[399,100])],objective=999,bound=999,dual=None,details={})
        accepted = check(HOST,EXACT,backend="z3",response=observation)
        self.assertTrue(accepted["observation"]["recovery"]["rounded"])
        self.assertEqual(accepted["transfer"]["objective"],18)
        self.assertEqual(accepted["observation"]["certificate"]["response"]["objective"],999)
        for values in [[0,dict(rat=[499,100])],[0,3]]:
            with self.assertRaisesRegex(Diagnostic,"E_BACKEND"):
                check(HOST,EXACT,backend="z3",response=dict(observation,values=values))
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            check(HOST,RELAX,backend="z3",response=observation)


class FixedMapKernel(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = certify(HOST,EXACT,goal="optimal")

    def test_original_and_refused(self):
        for name in ["hostMeaning","destMeaning","targetDefinition","forwardRule","backRule",
                     "exampleEncode","targetOptimum","originalBound","originalOptimum"]:
            self.assertIn(name,self.report["proof"]["axioms"])
        relaxed = certify(HOST,RELAX,goal="lower")
        self.assertEqual(relaxed["proof"]["host_claims"],["originalBound"])
        self.assertIn("invalidRecovery",relaxed["proof"]["axioms"])
        self.assertNotIn("backRule",relaxed["proof"]["axioms"])

    def test_maximum_uses_upper(self):
        t,p = tiny()
        r = certify(t,p,goal="optimal")
        self.assertEqual(r["transfer"]["objective"],5)
        self.assertEqual(r["terminal"],dict(point=[4],value=-8))
        weak = certify(t,change(p,dropped=[["only","cap"]]),goal="upper")
        self.assertEqual(weak["transfer"]["bounds"],dict(lower=None,upper=11))
        self.assertEqual(weak["refused"]["violated"][0]["rule"],"cap")

    def test_relaxed_infeasibility_transfers(self):
        t,p = tiny()
        data = json.loads(t)
        data["scenarios"][0]["rows"][0]["rhs"] = -3
        r = certify(json.dumps(data).encode(),change(p,dropped=[["only","floor"]]),goal="infeasible")
        self.assertEqual(r["proof"]["host_claims"],["originalEmpty"])
        self.assertNotIn("backRule",r["proof"]["axioms"])

    def test_kernel_rejects_wrong_scope_without_python_prechecks(self):
        t,p = tiny()
        r = check(t,p)
        q = derive(t,p)[1]
        bad = deepcopy(r)
        bad["transfer"]["bounds"]["upper"] = 6
        # Change one end of the trace, bypassing the Python rejection paths.
        for plan, target, record in [(change(p,offset=0),q,r),(p,change(q,constant=1),r),
                                     (p,q,bad),(change(p,dropped=[["only","floor"]]),q,r)]:
            module,names = _module(t,plan,target,record)
            status,_,log = kernel.check_module(kernel.ROOT,module,names)
            self.assertNotEqual(status,"accepted")
            self.assertIn("error",log)

    @skipUnless(find_spec("z3"),"optional Z3")
    def test_external_replay(self):
        t,p = tiny()
        r = certify(t,p,backend="z3")
        self.assertEqual(r["observation"]["certificate"]["response"]["status"],"sat")
        with patch("core.backends.solve", side_effect=AssertionError("must not rerun solver")):
            self.assertEqual(certify(t,p,backend="z3",replay=json.loads(json.dumps(r))),r)
        bad = deepcopy(r)
        bad["proof"]["host_claims"].clear()
        with self.assertRaisesRegex(Diagnostic,"E_REPLAY"):
            certify(t,p,backend="z3",replay=bad)

    def test_cli_refusal(self):
        argv = [str(D/"expanded.json"),str(D/"relax.json")]
        with TemporaryDirectory() as folder:
            path = Path(folder)/"invalid.json"
            path.write_text("null",encoding="ascii")
            for opts in [["--goal","optimal"],["--replay",str(path)],["--project","null"]]:
                out = StringIO()
                with redirect_stdout(out):
                    self.assertEqual(main(argv+opts),1)
                self.assertEqual(json.loads(out.getvalue())["status"],"rejected")
