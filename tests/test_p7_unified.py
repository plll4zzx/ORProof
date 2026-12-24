"""Public language, revision and direct stack controls."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from core.math import load
from orproof.driver import ROOT, study


class Unified(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        self.base = ROOT/"examples/p7/audit"
        self.src = (self.base/"dynamic.orp").read_text()
        self.raw = (self.base/"residual.json").read_bytes()

    def cli(self, *args, module="orproof", expected=0):
        p = subprocess.run([sys.executable,"-B","-m",module,*args],cwd=ROOT,
                           text=True,capture_output=True)
        self.assertEqual(p.returncode,expected,p.stderr+p.stdout[:500])
        return json.loads(p.stdout)

    def test_standard(self):
        data = self.out/"n.json"
        data.write_text('{"n":3}')
        p,c,a,s = ("examples/initialize.json","examples/contracts/family_optimal.json",
                   "examples/analysis/initialize.json","examples/program/initialize.orp")
        old = self.cli(p,c,a,s,"--dialect","orproof.program.text.v1","--data",data,
                       "--limit","100",module="frontends.program")
        args = ["--problem",p,"--contract",c,"--analysis",a,"--data",data,"--limit","100"]
        run = self.cli("run",*args,"--program",s,"--output",self.out/"run")
        self.assertEqual(load(self.out/"run/before.json"),old)
        proof = self.cli("prove",*args,"--program",s,"--output",self.out/"proof",
                         "--reviewed-lemma","library/Initialize.lean")
        self.assertEqual(proof["status"],"family_checked")
        self.assertEqual(run["revision"],proof["revision"])
        other = self.cli("run",*args,"--program",self.out/"run/program.json","--output",self.out/"json")
        self.assertNotEqual(run["revision"],other["revision"])
        self.assertEqual(load(self.out/"json/before.json"),old)

    def test_direct(self):
        src = self.out/"deep.orp"
        src.write_text(self.src.replace("call minimum = Count(3)",
                                        "call count = Count(16)\n  let minimum = count - 13"))
        args = ["--task",self.base/"residual.json","--program",src]
        check,run,proof = [self.cli(a,*args,"--output",self.out/a) for a in ("check","run","prove")]
        self.assertEqual({r["revision"] for r in (check,run,proof)},{check["revision"]})
        self.assertEqual([r["status"] for r in (check,run,proof)],["lowered","executed","instance_checked"])
        self.assertEqual(proof["point"],{"x":3,"y":6})
        self.assertEqual(load(self.out/"run/before.json"),load(self.out/"prove/before.json"))
        self.assertEqual(load(self.out/"prove/before.json")["cost"]["peak_frames"],18)
        self.assertFalse((self.out/"prove/after.json").exists())
        err = self.cli("run",*args,"--compare-depth","8","--output",self.out/"compare",expected=2)
        self.assertEqual(err["issue"]["diagnostic"]["code"],"E_BUDGET")

    def test_revision(self):
        base = self.out/"first"
        r = study(self.raw,self.src,base,action="run")
        self.assertEqual(study(self.raw,self.src,self.out/"same",action="run",receipt=base),r)
        for key,raw,src in (("declarations",self.raw,self.src.replace("lemma spare","lemma extra")),
                            ("model",self.raw.replace(b"units",b"items"),self.src)):
            out = self.out/key
            new = study(raw,src,out,action="run",previous=base,receipt=base)
            self.assertEqual(new["parent"],r["revision"])
            self.assertIn(key,new["changed"])
            self.assertEqual(new["issue"]["reason"],"revision mismatch")
            if key=="declarations":
                self.assertEqual(load(out/"ir.json")["typed"],load(base/"ir.json")["typed"])

    def test_tamper(self):
        base = self.out/"first"
        study(self.raw,self.src,base,action="run")
        for name in ("before.json","ir.json","report.json"):
            path = base/name
            original = path.read_bytes()
            path.write_text("{}")
            r = study(self.raw,self.src,self.out/name,action="run",receipt=base)
            self.assertEqual(r["status"],"open")
            self.assertEqual(r["issue"]["stage"],"replay")
            path.write_bytes(original)

    def test_stop(self):
        for old,new,fuel,code,line in (("Count(k - 1)","Count(k)",100000,"E_RANK",11),
                                        ("decreases units - i","decreases units",100000,"E_RANK",22),
                                        ("","",4,"E_FUEL",9)):
            r = study(self.raw,self.src.replace(old,new),self.out/str(line),fuel=fuel)
            self.assertEqual(r["issue"]["diagnostic"]["code"],code)
            self.assertEqual(r["issue"]["source"]["line"],line)
            self.assertNotIn("audit",r)
