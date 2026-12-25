"""M4.16 G4–G6. Check the import closure, universal cuts and independent executions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from core.math import load
from formal import kernel
from orproof.driver import ROOT,study


class Composition(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        ex = ROOT/"examples"
        self.standard = (ex/"step_capacity.json",ex/"contracts/family_optimal.json",
                         ex/"analysis/increments.json",[])
        self.base = ex/"p7/audit"
        for name in ("Batch","Pairs","increments","batches"):
            self.write(name,(self.base/(name+".orp")).read_text())
        self.source = (self.work/"batches.orp").read_text()

    def write(self,name,source):
        (self.work/(name+".orp")).write_text(source,encoding="utf8")

    def check(self,out,name="batches",*,source=None,action="prove",**options):
        entry = self.work/(name+".orp")
        if action!="lemmas":
            options["standard"] = self.standard
        return study(None,entry.read_text() if source is None else source,self.work/out,
                     entry=entry,action=action,limit=100,**options)

    def test_two_consumers_and_replay(self):
        for name in ("increments","batches"):
            with self.subTest(name=name):
                check = self.check(name+"-check",name,action="check")
                self.assertEqual(check["status"],"lowered",check.get("issue"))
                proof = self.check(name,name)
                self.assertEqual(proof["status"],"family_checked",proof.get("issue"))
                self.assertEqual(proof["revision"],check["revision"])
                self.assertIn("host_lemma2",proof["math_axioms"])
                self.assertEqual(self.check(name+"-cold",name,receipt=self.work/name),proof)
                self.assertEqual(load(self.work/name/"feedback.json")["pending"],[])
                if name=="batches":
                    self.assertEqual(proof["correspondence"]["trace_replay"],"not_requested")
                    self.assertEqual(proof["correspondence"]["reference_execution"],"proved")
                    self.assertEqual(proof["native_refinement"],"open")

    def test_diamond_and_standalone(self):
        r = self.check("math","Batch",action="lemmas")
        self.assertEqual(r["status"],"lemmas_checked",r.get("issue"))
        src = self.source.replace("import math Batch","import math Batch\nimport math Pairs")
        r = self.check("diamond",action="check",source=src)
        self.assertEqual(len(r["declarations"]),3)
        self.assertEqual(r["declarations"][2]["dependencies"],["grows","space"])
        ir = load(self.work/"diamond/ir.json")
        self.assertEqual(ir["modules"]["Pairs.orp"]["source"].encode("utf8"),(self.work/"Pairs.orp").read_bytes())
        self.assertEqual(len(ir["modules"]["batches.orp"]["imports"]),2)

    def test_missing_cycle_clash_and_scope(self):
        for key,body in (("missing","import math Unknown"),("cycle","import math Batch"),
                         ("clash","import math Pairs\nlemma grows(n) = n == n"),
                         ("body","algorithm Sneak() implements host\n  return x = 0"),
                         ("escape","import math ../Other")):
            with self.subTest(key=key):
                self.write("Batch","math v1\n"+body+"\n")
                r = self.check(key,action="check")
                self.assertEqual(r["status"],"open")
                issue = r["issue"]
                self.assertEqual(issue["source"]["chain"],["batches.orp","Batch.orp"])
                self.assertEqual(issue["source"]["line"],3 if key=="clash" else 2)
                if key=="clash":
                    self.assertEqual(issue["diagnostic"]["actual"]["previous"]["file"],"Pairs.orp")
        self.write("Batch","math v1\nlemma seen(n) = n <= space[n]\n")
        r = self.check("hidden",action="check",source=self.source.replace(
            "import math Batch","import math Pairs\nimport math Batch"))
        self.assertEqual(r["issue"]["diagnostic"]["code"],"E_IMPORT")

    def test_dependency_revision(self):
        old = self.work/"old"
        r = self.check("old","increments")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        pairs = (self.work/"Pairs.orp").read_text()
        self.write("Pairs",pairs.replace("2 * n","0 - n"))
        stale = self.check("stale","increments",receipt=old,previous=old)
        self.assertEqual(stale["issue"]["reason"],"revision mismatch")
        self.assertIn("modules",stale["changed"])
        self.assertEqual({d["change"] for d in stale["declaration_changes"]},{"changed"})
        failed = self.check("failed","increments",previous=old)
        self.assertEqual(failed["issue"]["source"]["chain"],["increments.orp","Batch.orp","Pairs.orp"])
        self.assertEqual(failed["issue"]["lemma"],"grows")
        self.assertFalse((self.work/"failed/family.json").exists())
        self.write("Pairs",pairs+"# revised\n")
        fresh = self.check("reproved","increments",previous=old)
        self.assertEqual(fresh["status"],"family_checked",fresh.get("issue"))
        self.assertEqual(fresh["changed"],["modules"])
        self.assertEqual(load(self.work/"reproved/feedback.json")["work"]["hits"],[])

    def test_preconditions(self):
        for out,old,new,line in (("bounds","maximize(1,","maximize(2,",19),
                                 ("helper","0 <= slots","2 <= slots",20)):
            with self.subTest(out=out):
                r = self.check(out,source=self.source.replace(old,new))
                self.assertEqual(r["status"],"open")
                info = load(self.work/out/"feedback.json")
                issue = r["issue"]
                self.assertTrue(issue["obligation"].startswith("requires"),issue)
                self.assertEqual(issue["source"]["line"],line)
                self.assertTrue(issue["premises"])
                self.assertIn("⊢",info["diagnostics"])
                self.assertTrue(info["pending"])

    def test_bad_rank_and_missing_fact(self):
        bad = self.check("rank",source=self.source.replace("slots - 1","slots"))
        self.assertEqual(bad["status"],"open")
        self.assertIn(9,[s["source"]["line"] for s in bad["issue"]["sites"]])
        redundant = self.check("redundant",source=self.source.replace(" invariant target <= capacity",""))
        self.assertEqual(redundant["status"],"family_checked",redundant.get("issue"))
        weak = self.check("weak",source=self.source.replace("  ensures space[result] <= room",""))
        self.assertEqual(weak["status"],"open")
        self.assertEqual(weak["issue"]["source"]["line"],22)
        self.assertTrue(weak["issue"]["obligation"].startswith("requires"))

    def test_declarations_without_algorithm(self):
        self.write("Definitions","math v1\nfunction sizeOf(n) = 2 * n\n")
        result = self.check("definitions","Definitions",action="lemmas")
        self.assertEqual(result["status"],"lemmas_checked")
        self.assertIn("host_term0",(self.work/"definitions/Replay.lean").read_text())
        absent = self.check("absent",source="program v1\nimport math Batch\n")
        self.assertEqual(absent["issue"]["stage"],"parse")
        self.assertEqual(absent["family"],"open")
        self.assertNotIn("correspondence",absent)

    def test_trace_and_corruption(self):
        data = self.work/"data.json"
        data.write_text('{"capacity":5}')
        self.standard[-1].append(data)
        r = self.check("trial")
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        proof = load(self.work/"trial/family.json")
        self.assertEqual(proof["observations"][0]["paths"][0]["point"],{"x":2})
        self.assertEqual(proof["boundary"]["trace_replay"],"proved")
        self.assertEqual(proof["boundary"]["runtime_refinement"],"open")
        for name in ("solverOptimal","segments","sourceTranslation","translation","familyBound",
                     "executionFamily","stack0","matches0","instanceTranslation"):
            self.assertIn("host_"+name,proof["axioms"])
        code = proof["target_source"]
        # Corrupt both host and candidate data. Independent equality and
        # execution proofs must still reject the changed programs and logs.
        for old,new in ((r'\"state\",\"count\",0',r'\"state\",\"count\",1'),
                        ("segmentOf layout structured inputs 0 none","segmentOf layout structured inputs 1 none"),
                        (r'\"answer\":[[2]]',r'\"answer\":[[3]]')):
            with self.subTest(old=old):
                self.assertIn(old,code)
                status,_,_ = kernel.audited_module(kernel.ROOT,code.replace(old,new),list(proof["axioms"]))
                self.assertNotEqual(status,"accepted")
        (self.work/"trial/Family.lean").write_text("-- replaced")
        bad = self.check("edited",receipt=self.work/"trial")
        self.assertEqual(bad["issue"]["reason"],"Family.lean mismatch")
        self.assertNotIn("correspondence",bad)

    def test_all_choices(self):
        src = (ROOT/"examples/program/obligations/combined.orp").read_text()
        r = self.check("choice",source=src)
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(r["correspondence"]["segment_translation"],"proved")
