"""Reproduce public research submissions in fresh Python processes, without an Agent."""
from copy import deepcopy
import json
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from checks import m1, m416
from core.math import identity, load
from orproof import research as api
from orproof.driver import ROOT, save


def reference():
    ex = ROOT/"examples"
    files = {n+".orp":(ex/"p7/audit"/(n+".orp")).read_text(encoding="utf8")
             for n in ("batches","Pairs","Batch")}
    return dict(problem=load(ex/"step_capacity.json"),contract=load(ex/"contracts/family_optimal.json"),
                analysis=load(ex/"analysis/increments.json"),data=dict(capacity=5),
                budget=dict(attempts=2,fuel=100000,limit=100),
                candidate=dict(entry="batches.orp",files=files))


def ranks(given):
    candidate = deepcopy(given)
    files = candidate["files"]
    files["batches.orp"] = (files["batches.orp"].replace("-> Nat","-> Nat\n  decreases slots")
                            .replace("<= capacity","<= capacity decreases 7 - count")
                            .replace("while used < target","while used < target decreases target - used"))
    return candidate


def trial(repair=False):
    # A fixed developer control. Never infer autonomous discovery from its result.
    text = "program v1\nimport math Price\nalgorithm Thresholds() implements host\n"
    if repair:
        text += "".join(f"  if capacity < price[{i+1}]\n    return x = {i}\n" for i in range(7))
    text += "  return x = "+("7" if repair else "0")+"\n"
    math = ("math v1\nfunction price(n) = "+("2 * n" if repair else "n + n")+
            "\nlemma enough(n) "+("when 0 <= n " if repair else "")+"= n <= price[n]\n")
    return dict(entry="Trial.orp",files={"Trial.orp":text,"Price.orp":math})


class Research(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        self.ref = self.out/"reference.json"
        save(self.ref,reference())

    def cli(self,name,*args,code=0):
        run = subprocess.run([sys.executable,"-B","-m","orproof","research",*args,
                              "--output",self.out/name],cwd=ROOT,capture_output=True,text=True)
        self.assertEqual(run.returncode,code,(run.stdout,run.stderr))
        return json.loads(run.stdout)

    def test_external_revisions_and_controls(self):
        issued = self.cli("packets","--prepare",self.ref)
        def packet(arm):
            return ("--packet",self.out/"packets"/(arm+".json"),"--expect",issued["packets"][arm])
        b = load(packet("B")[1])["given"]
        self.assertFalse(any(t in json.dumps(b) for t in ("lemma","invariant","ensures","decreases")))
        self.assertIsNone(load(packet("C")[1])["given"])
        self.assertEqual(self.cli("a",*packet("A"))["status"],"family_checked")
        for name,c in [("b",ranks(b)),("bad",trial()),("good",trial(True))]:
            save(self.out/(name+".json"),c)
        result = self.cli("b",*packet("B"),"--candidate",self.out/"b.json",code=2)
        self.assertEqual(result["first_failure"]["issue"]["diagnostic"]["code"],"E_INVARIANT")
        self.assertEqual(self.cli("missing",*packet("C"))["status"],"not_submitted")
        result = self.cli("c0",*packet("C"),"--candidate",self.out/"bad.json",code=2)
        self.assertEqual(result["first_failure"]["issue"]["lemma"],"enough")
        result = self.cli("c",*packet("C"),"--previous",self.out/"c0","--candidate",self.out/"good.json")
        self.assertEqual(result["status"],"family_checked")
        self.assertEqual(result["first_failure"]["index"],0)
        report = load(self.out/"c/1/proof/report.json")
        self.assertEqual(report["correspondence"]["reference_execution"],"proved")
        self.assertIn("modules",report["changed"])
        self.assertEqual(self.cli("limit",*packet("C"),"--previous",self.out/"c",
                                  "--candidate",self.out/"bad.json",code=2)["reason"],"attempt budget exhausted")
        args = ("--compare",self.ref,"--expect",issued["plan"],"--receipts",
                self.out/"a",self.out/"b",self.out/"c")
        review = self.cli("comparison",*args)
        self.assertTrue(review["algorithm_controlled"])
        self.assertEqual(review["observations"]["C"]["outcome"],"repaired")
        self.assertEqual(review["observations"]["B"]["first_failed_stage"],"lower")
        self.assertEqual(review["attribution"],"undetermined")
        self.assertEqual(self.cli("again",*packet("B"),"--replay",self.out/"b",code=2),result_b(self.out))
        (self.out/"b/0/proof/feedback.json").write_text("{}")
        self.assertEqual(self.cli("stale",*packet("B"),"--replay",self.out/"b",code=2)["reason"],
                         "receipt mismatch")
        self.assertEqual(self.cli("mixed",*packet("C"),"--replay",self.out/"b",code=2)["reason"],
                         "receipt mismatch")
        changed = reference()
        changed["budget"]["fuel"] += 1
        save(self.out/"other.json",changed)
        self.assertEqual(self.cli("drift","--compare",self.out/"other.json",*args[2:],code=2)["reason"],
                         "plan mismatch")

    def test_shape_and_algorithm_drift(self):
        full = reference()["candidate"]
        plain = api.algorithm(full)
        self.assertEqual(api.algorithm(ranks(plain)),plain)
        changed = ranks(plain)
        changed["files"]["batches.orp"] = changed["files"]["batches.orp"].replace("7","8")
        self.assertNotEqual(api.algorithm(changed),plain)
        for name in ("../escape.orp","Batch.orp/../X.orp","batch.orp","x.lean"):
            candidate = deepcopy(full)
            candidate["files"][name] = ""
            with self.assertRaises(ValueError):
                api.bundle(candidate)
        for value in (True,-1,33):
            with self.assertRaises(ValueError):
                api.validate_budget(dict(attempts=value,fuel=1,limit=2))

    def test_wrong_straight_line(self):
        candidate = trial(True)
        candidate["files"]["Trial.orp"] = "program v1\nalgorithm Try() implements host\n  return x = 0\n"
        p = api.packets(reference())["C"]
        result = api.submit(p,identity(api.SCHEMA,p),self.out,candidate)
        self.assertEqual(result["status"],"open")
        self.assertTrue(result["attempts"][0]["pending"])
        self.assertEqual(result["first_failure"]["issue"]["stage"],"family")


def result_b(folder):
    return {k:v for k,v in load(folder/"b/report.json").items() if k!="attempts"}


class Evidence(unittest.TestCase):
    def test_partial_mixed_and_tampered(self):
        groups = {k:["tests.test_"+k] for k in m416.GROUPS}
        plan = dict(version=dict(inventory="fixed"),budget=dict(retries=0),
                    groups=groups,domains=[["case"]],extensions=[["family"]])
        runtime = dict(system=platform.system(),machine=platform.machine(),python=platform.python_version())
        records = {k:dict(schema=m1.RUN,suite="portable",version=plan["version"],runtime=runtime,
                          tests={names[0]:"passed"},ran=1,status="observed",incidents=[],acceptance="open")
                   for k,names in groups.items()}
        result = m416.summarize(plan,records)
        self.assertEqual(result["acceptance"],"open")
        self.assertIn("independent_replay",result["pending"])
        with self.assertRaises(ValueError):
            m416.summarize(plan,dict(records,domains=dict(records["domains"],version={})))
        with self.assertRaises(ValueError):
            m416.summarize(plan,dict(records,extensions=dict(records["extensions"],tests={})))
        with self.assertRaises(ValueError):
            m416.summarize(plan,{"targeted":records["targeted"]})
        records["domains"].update(tests={"tests.test_domains":"failed"},status="failed")
        self.assertIn("domains",m416.summarize(plan,records)["pending"])
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            for key,value in dict(records,plan=plan,report=result).items():
                save(folder/(key+".json"),value)
            with self.assertRaises(ValueError):
                m416.verify(plan,folder,identity(m416.SCHEMA,result))
