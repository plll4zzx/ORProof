"""Submitted proof steps, parametric objects and their use in program contracts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from core.math import load
from orproof.driver import ROOT, study
from orproof.research import algorithm


class Construction(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        ex = ROOT/"examples"
        self.files = {p.name:p.read_text() for p in (ex/"p7/construction").glob("*.orp")}
        for name,body in self.files.items():
            (self.root/name).write_text(body)
        data = self.root/"data.json"
        data.write_text('{"capacity":5}')
        self.standard = (ex/"step_capacity.json",ex/"contracts/family_optimal.json",
                         ex/"analysis/increments.json",[data])

    def check(self,name,entry="Facts.orp",source=None,**options):
        path = self.root/entry
        if entry=="Pack.orp":
            options["standard"] = self.standard
        else:
            options["action"] = "lemmas"
        out = self.root/name
        report = study(None,path.read_text() if source is None else source,out,entry=path,limit=100,**options)
        return report,load(out/"feedback.json")

    def test_parametric_proof_and_induction(self):
        for name in ("Facts","Reasoning"):
            r,f = self.check(name,name+".orp")
            self.assertEqual(r["status"],"lemmas_checked",r.get("issue"))
            self.assertEqual(f["pending"],[])
            self.assertTrue(all("sorryAx" not in v for v in r["axioms"].values()))
        graph = load(self.root/"Facts/feedback.json")["proof_graph"]
        self.assertEqual(graph["math.rotate"]["depends"],["math.commute"])
        self.assertIn("math.exchange",graph["math.commute"]["depends"])
        self.assertEqual(f["proof_graph"]["math.same"]["depends"],["math.repeat"])

    def test_proof_erasure_scope_and_injection(self):
        skeleton = algorithm(dict(entry="Pack.orp",files=self.files))["files"]
        self.assertNotIn("prove Product",skeleton["Pack.orp"])
        self.assertNotIn("rewrite",skeleton["Facts.orp"])
        self.assertIn("object Pair",skeleton["Objects.orp"])
        for i,source in enumerate((
            "theorem x(n:Int) = n == n by\n  sorry",
            "theorem x(n:Int) = n == n by\n  exact unknown(n)",
            "theorem x(n:Int) = n == n by\n  rfl axiom",
            "def hidden(p:Pair[Int,Int]) : Int = left(p)",
            "theorem x(n:Int) = n == n by\n  have h = x(n)\n  exact h",
            "object X[A](v:A,v:A)")):
            r,_ = self.check("bad"+str(i),source="math v1\n"+source+"\n")
            self.assertEqual(r["issue"]["stage"],"parse")
            self.assertFalse((self.root/("bad"+str(i))/"Replay.lean").exists())

    def test_type_and_proof_errors(self):
        r,_ = self.check("wrong",source="math v1\ndef wrong(x:Int) : Nat = x\n")
        self.assertEqual(r["status"],"open")
        self.assertEqual(r["issue"]["definition"],"wrong")
        bad = self.files["Facts.orp"].replace("  rewrite first\n","")
        r,f = self.check("missing",source=bad)
        self.assertEqual(f["direct"],["math.rotate"])
        self.assertEqual(r["issue"]["source"]["line"],len(bad.splitlines()))
        self.assertEqual(r["issue"]["step"],"exact")

    def test_contract_uses_lemma(self):
        r,f = self.check("verified","Pack.orp")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(r["correspondence"]["reference_execution"],"proved")
        self.assertIn("math.rotate",f["proof_graph"]["cut2"]["depends"])
        code = (self.root/"verified/Family.lean").read_text()
        self.assertIn("have fact0 := (lemma6 s.v0 s.v1 s.v2)",code)
        self.assertIn("ORProof.expectTheorem `lemma6",code)
        changed = self.files["Pack.orp"].replace("prove Product using rotate(a,b,c)\n","")
        failed,info = self.check("removed","Pack.orp",changed,previous=self.root/"verified")
        self.assertEqual(failed["lowered"],r["lowered"])
        self.assertEqual(failed["status"],"open")
        self.assertEqual(info["direct"],["cut2"])
        self.assertIn("familyBound",info["blocked"])
        self.assertEqual(self.check("replay","Pack.orp",receipt=self.root/"verified")[0],r)

    def test_import_edit_rejects_receipt_and_blocks_program(self):
        r,_ = self.check("base")
        self.assertEqual(r["status"],"lemmas_checked")
        obj = self.root/"Objects.orp"
        obj.write_text(obj.read_text().replace("  ac_rfl","  rfl"))
        stale,_ = self.check("stale",receipt=self.root/"base")
        self.assertEqual(stale["issue"]["reason"],"revision mismatch")
        r,f = self.check("changed","Pack.orp")
        self.assertEqual(r["issue"]["stage"],"math")
        self.assertEqual(r["issue"]["source"]["file"],"Objects.orp")
        self.assertEqual(f["direct"],["math.exchange"])
        self.assertIn("math.rotate",f["blocked"])
        self.assertFalse((self.root/"changed/Family.lean").exists())

    def test_guarded_loop_instantiation(self):
        proof = ("theorem bound(n:Int) when n <= 7 = n < 8 by\n  omega\n"
                 "prove entry loop 1 using bound(count)\n")
        src = self.files["Pack.orp"].replace("prove Product",proof+"prove Product")
        r,f = self.check("guard","Pack.orp",src)
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertIn("math.bound",f["proof_graph"]["cut1"]["depends"])
        bad,_ = self.check("guarded","Pack.orp",src.replace("when n <= 7","when n < 7"))
        self.assertEqual(bad["status"],"open")
        self.assertEqual(bad["issue"]["stage"],"family")
        missing,_ = self.check("unknown","Pack.orp",src.replace("loop 1","loop 9"))
        self.assertEqual(missing["issue"]["diagnostic"]["code"],"E_NAME")
