"""Real Lean checks for object state, recursive traversal and execution evidence."""
from tempfile import TemporaryDirectory
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.math import load
from formal import kernel
from orproof.driver import ROOT, study


class ObjectState(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.examples = ROOT/"examples/p7/construction"
        for name in ("Buffer.orp","Batches.orp"):
            (self.root/name).write_bytes((self.examples/name).read_bytes())
        self.entry = self.root/"Batches.orp"

    def check(self,key,source=None,action="evaluate",**options):
        out = self.root/key
        report = study(None,source if source is not None else self.entry.read_text(),
                       out,entry=self.entry,action=action,**options)
        return report,load(out/"feedback.json")

    def test_batch_correspondence(self):
        r,f = self.check("base")
        self.assertEqual(r["status"],"executed",r.get("issue"))
        self.assertEqual(r["output"],{"total":3,"sum":21})
        self.assertEqual(r["state_correspondence"],["push","assemble"])
        self.assertEqual(f["pending"],[])
        updates = [g for g in f["goals"] if g["kind"].startswith("updateEq1_")]
        self.assertEqual([g["step"] for g in updates],["state","update","update","length"])
        self.assertEqual([g["source"]["line"] for g in updates],[4,5,6,3])
        self.assertTrue(all(g["source"]["file"]=="Buffer.orp" for g in updates))
        self.assertEqual([g.get("field") for g in updates],[None,"items","count",None])
        self.assertIn("math.counted",f["proof_graph"]["math.assembled"]["depends"])
        for name in ("stateEq1","host_stateEq1","stateEq8","host_stateEq8"):
            self.assertIn(name,r["evaluation_axioms"])
        self.assertEqual(sum(n.startswith("host_observed") for n in r["evaluation_axioms"]),2)
        self.assertEqual(self.check("replay",receipt=self.root/"base")[0],r)
        (self.root/"base/Evaluation.lean").write_text("altered")
        replay,_ = self.check("changed",receipt=self.root/"base")
        self.assertEqual(replay["issue"]["reason"],"Evaluation.lean mismatch")
        self.assertNotIn("output",replay)

    def test_sequential_nested_updates(self):
        src = """math v1
object Cell[T](value:T)
object Register[T](cell:Cell[T], mirror:T)
machine store[T](r:Register[T], x:T) : Register[T]
  state s = r
  update cell = Cell(x)
  update mirror = value(cell(s))
theorem latest[T](r:Register[T], x:T) = mirror(store(r,x)) == x by
  rfl
observe readback() : Int = mirror(store(Register(Cell(7),2),-9))
"""
        r,_ = self.check("ok",src)
        self.assertEqual(r.get("output"),{"readback":-9},r.get("issue"))
        a,b = src.splitlines()[5:7]
        bad,_ = self.check("order",src.replace(a+"\n"+b,b+"\n"+a))
        self.assertEqual(bad["issue"]["lemma"],"latest")
        self.assertNotIn("output",bad)
        wrong,_ = self.check("field",src.replace("update mirror","update value"))
        self.assertEqual(wrong["issue"]["stage"],"parse")

    def test_recursive_proof_failure(self):
        src = self.entry.read_text().replace("specialize ih(push(x,b))","specialize ih(b)")
        r,f = self.check("step",src)
        self.assertEqual(r["issue"]["lemma"],"streamed")
        self.assertEqual(r["issue"]["step"],"exact")
        self.assertIn("math.streamed",f["direct"])
        self.assertNotIn("output",r)
        src = self.entry.read_text().replace("  rewrite fusion(xs,ys,b)\n","")
        r,_ = self.check("missing",src)
        self.assertEqual(r["issue"]["lemma"],"assembled")
        self.assertEqual(r["issue"]["step"],"change")

    def test_corrupt_execution_result(self):
        real = kernel.audited_module
        def corrupted(root,source,names):
            status,axioms,log = real(root,source,names)
            if "#eval" in source:
                self.assertIn("ORP0=14",log)
                log = log.replace("ORP0=14","ORP0=15")
            return status,axioms,log
        with patch.object(kernel,"audited_module",corrupted):
            r,_ = self.check("false","math v1\nobserve result() : Int = 7 + 7\n")
        self.assertEqual(r["issue"]["reason"],"unproved execution output")
        self.assertNotIn("output",r)

    def test_import_revision_and_scope(self):
        r,_ = self.check("base",action="lemmas")
        self.assertEqual(r["status"],"lemmas_checked")
        dep = self.root/"Buffer.orp"
        dep.write_text(dep.read_text().replace("update count = count(s) + 1","update count = count(s) + 2"))
        stale,_ = self.check("stale",action="lemmas",receipt=self.root/"base")
        self.assertEqual(stale["issue"]["reason"],"revision mismatch")
        r,f = self.check("bad",previous=self.root/"base")
        self.assertEqual(r["issue"]["source"]["file"],"Buffer.orp")
        self.assertIn("math.pushed",f["direct"])
        self.assertNotIn("output",r)
        for i,decl in enumerate(("observe result(x:Int) : Int = x","observe result() : Nat = 1",
                                 "machine f(x:Int) : Int\n  state s = x\n  update k = 1",
                                 "observe result() : Int = s","observe result() : Int = sorry")):
            r,_ = self.check("reject"+str(i),"math v1\n"+decl+"\n")
            self.assertEqual(r["issue"]["stage"],"parse")
            self.assertFalse((self.root/("reject"+str(i))/"Replay.lean").exists())

    def test_object_argument_in_program_contract(self):
        ex = ROOT/"examples"
        data = self.root/"input.json"
        data.write_text('{"capacity":5}')
        standard = (ex/"step_capacity.json",ex/"contracts/family_optimal.json",
                    ex/"analysis/increments.json",[data])
        self.entry = self.root/"StatePack.orp"
        self.entry.write_bytes((self.examples/self.entry.name).read_bytes())
        r,f = self.check("family",action="prove",standard=standard,limit=100)
        self.assertEqual(r["status"],"family_checked",r.get("issue"))
        self.assertEqual(r["correspondence"]["reference_execution"],"proved")
        self.assertIn("math.save",f["proof_graph"]["cut2"]["depends"])
        self.assertIn("math.rotateState",f["proof_graph"]["cut2"]["depends"])
        wrong = self.entry.read_text().replace("update count = c\n","update count = c + 1\n")
        bad,fb = self.check("off",wrong,action="prove",standard=standard,limit=100)
        self.assertEqual(bad["lowered"],r["lowered"])
        self.assertEqual(bad["status"],"open")
        self.assertIn("cut2",fb["direct"])
        self.assertIn("familyBound",fb["blocked"])

    def test_translation_mismatch(self):
        from orproof.construction import Builder
        original = Builder.machine
        def broken(builder,*args):
            run,item = original(builder,*args)
            item["value"] = item["value"].replace("(1)","(2)")
            return run,item
        src = """math v1
object Box(number:Int)
machine inc(b:Box) : Box
  state s = b
  update number = number(s) + 1
observe result() : Int = number(inc(Box(3)))
"""
        with patch.object(Builder,"machine",broken):
            r,f = self.check("broken",src)
        self.assertEqual(r["status"],"open")
        self.assertIn("stateEq1",r["math_errors"])
        self.assertEqual(r["issue"]["obligation"],"stateEq1")
        detail = r["issue"]["first_update"]
        self.assertEqual(detail["obligation"],"updateEq1_1")
        self.assertEqual(detail["source"]["line"],5)
        self.assertEqual(detail["field"],"number")
        write = next(g for g in f["goals"] if g["kind"]==detail["obligation"])
        self.assertEqual(write["definition"],"inc")
        self.assertEqual(write["source"],detail["source"])
        self.assertTrue(write["errors"])
        self.assertIn("math.inc",f["direct"])
        self.assertNotIn("output",r)
