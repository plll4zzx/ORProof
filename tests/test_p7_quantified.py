"""Universal proofs, concrete negative controls, revision reuse and feedback binding."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from core.math import load
from orproof.driver import ROOT,study


class Quantified(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        self.ex = ROOT/"examples"
        self.scalar = (self.ex/"step_capacity.json",self.ex/"contracts/family_optimal.json",
                       self.ex/"analysis/increments.json",[])
        self.source = (self.ex/"p7/audit/quantified.orp").read_text()
        self.path = self.ex/"program/obligations"

    def test_math(self):
        src = self.source.replace("lemma first", """lemma copy(n) = forall i in positions(n), exists k in positions(n) witness i, twice[k] == twice[i]
lemma first""")
        r = study(None,src,self.out/"math",action="lemmas")
        self.assertEqual(r["status"],"lemmas_checked",r.get("issue"))
        d = r["declarations"]
        self.assertEqual(d[2]["dependencies"],["twice"])
        self.assertEqual(d[3]["dependencies"],["ordered","positions"])
        self.assertIn("host_lemma4",r["axioms"])
        self.assertEqual(load(self.out/"math/feedback.json")["pending"],[])

    def test_quantified_use_and_invalid_witness(self):
        src = self.source.replace("lemma first", """lemma step(i) when 0 <= i = i <= twice[i]
lemma applyStep(n) = forall i in positions(n), i <= twice[i] using step(i)
lemma first""")
        r = study(None,src,self.out/"use",action="lemmas")
        self.assertEqual(r["status"],"lemmas_checked",r.get("issue"))
        self.assertIn("step",r["declarations"][5]["dependencies"])
        bad = study(None,src.replace("witness 0","witness n"),self.out/"bad",action="lemmas")
        self.assertEqual(bad["issue"]["lemma"],"first")
        self.assertEqual(bad["status"],"open")

    def test_scope_and_types(self):
        for i,(before,after) in enumerate((
                ("function twice","function positions"),
                ("state delta","state twice"),
                ("forall j","forall i"),
                ("forall i","forall n"),
                ("forall i in positions(n)","forall i in ordered(n)"),
                ("witness 0","witness i"),
                ("witness 0","witness true"),
                ("twice[i] <=","twice[true] <="),
                ("in positions(n)","in positions(free)"),
                ("ordered(i, j) = twice[i]","ordered(i, j) = unknown[i]"),
                ("twice[i] == 0","twice[i]"))):
            with self.subTest(after=after):
                r = study(None,self.source.replace(before,after),self.out/str(i),action="lemmas")
                self.assertEqual(r["status"],"open")
                self.assertEqual(r["issue"]["stage"],"parse")
                self.assertIn("source",r["issue"])

    def test_math_gate_and_dependencies(self):
        src = self.source.replace("2 * i","0 - i")
        prev = self.out/"prev"
        study(None,self.source,prev,action="check",standard=self.scalar)
        r = study(None,src,self.out/"failed",standard=self.scalar,previous=prev)
        self.assertEqual(r["status"],"open")
        self.assertEqual(r["issue"]["stage"],"math")
        self.assertEqual(r["issue"]["lemma"],"monotone")
        self.assertEqual(r["issue"]["source"]["line"],5)
        self.assertFalse((self.out/"failed/family.json").exists())
        changes = {x["name"]:x["change"] for x in r["declaration_changes"]}
        self.assertEqual(changes["positions"],"unchanged")
        for name in ("monotone","ordered","twice","first"):
            self.assertEqual(changes[name],"changed")

    def test_repair(self):
        broken = self.out/"guard"
        src = (self.path/"guard.orp").read_text()
        failed = study(None,src,broken,standard=self.scalar)
        self.assertEqual(failed["status"],"open")
        info = load(broken/"feedback.json")
        pending = [g for g in info["goals"] if g["key"] in info["pending"]]
        self.assertEqual([g["kind"] for g in pending],["progress"])
        self.assertTrue(pending[0]["premises"])
        self.assertEqual(info["bindings"]["inputs"][0]["name"],"capacity")
        self.assertEqual(info["bindings"]["locals"][0]["name"],"count")
        self.assertEqual(pending[0]["source"]["line"],7)
        witness, = info["witnesses"]
        self.assertEqual(witness["input"],{"capacity":2})
        self.assertEqual(witness["diagnostic"]["code"],"E_NO_ACTION")
        # The old proof file must never seed a cache.
        (broken/"family.json").write_text("{}")
        out = self.out/"fixed"
        r = study(None,self.source,out,standard=self.scalar,previous=broken)
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(r["math_audit"],"accepted")
        info = load(out/"feedback.json")
        self.assertTrue(info["cold_checked"])
        self.assertEqual(len(info["work"]["hits"]),4)
        self.assertEqual(info["cold_work"]["hits"],[])
        self.assertEqual(info["pending"],[])
        self.assertEqual({d["change"] for d in info["changes"]},{"changed","retained"})
        self.assertEqual(info["boundary"]["runtime_refinement"],"open")
        self.assertTrue(any(d["kind"]=="rank_decrease" for d in info["goals"]))

    def test_full_input_vector_and_replay(self):
        src = (self.path/"select.orp").read_text()
        args = (self.ex/"independent.json",self.scalar[1],self.ex/"analysis/select.json",[])
        out = self.out/"fold"
        r = study(None,src,out,standard=args)
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        proof = load(out/"family.json")
        for name in ("prefixLaws","familyBound","directExecution","stackFamily","stackGuarantee"):
            self.assertIn("host_"+name,proof["axioms"])
        self.assertEqual(proof["step_bounds"][0]["inputs"],{"n":3})
        self.assertEqual(r,study(None,src,self.out/"again",standard=args,receipt=out))
        (out/"feedback.json").write_text("{}")
        bad = study(None,src,self.out/"bad",standard=args,receipt=out)
        self.assertEqual(bad["issue"]["reason"],"feedback mismatch")

    def test_vector_wrong_choice(self):
        src = (self.path/"select.orp").read_text().replace("0 <= gain[i]","gain[i] <= 0").replace(
            "take == 0 and gain[i] <= 0","take == 0 and 0 <= gain[i]")
        data = self.out/"input.json"
        data.write_text('{"n":1,"gain":[4]}')
        args = (self.ex/"independent.json",self.scalar[1],self.ex/"analysis/select.json",[data])
        r = study(None,src,self.out/"wrong",standard=args,limit=8)
        self.assertEqual(r["status"],"open")
        info = load(self.out/"wrong/feedback.json")
        self.assertEqual(info["witnesses"][0]["status"],"counterexample")
        self.assertTrue(info["pending"])
        self.assertEqual(info["boundary"]["stack_walk"],"open")
