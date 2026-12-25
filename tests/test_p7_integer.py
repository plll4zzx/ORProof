"""U4–U6. Real solver processes, adversarial replies and Lean transfer proofs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from core.math import load
from orproof.driver import ROOT,study


class IntegerBlocks(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        base = ROOT/"examples/p7/audit"
        self.raw = (base/"residual.json").read_bytes()
        self.src = (base/"coupled.orp").read_text()
        self.other = (base/"complement.json").read_bytes()
        self.offset = (base/"offset.orp").read_text()

    def test_coupling(self):
        check = study(self.raw,self.src,self.out/"check",action="check")
        self.assertEqual(check["status"],"lowered")
        self.assertEqual(check["children"],[])
        out = self.out/"prove"
        r = study(self.raw,self.src,out)
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual(check["revision"],r["revision"])
        self.assertEqual(r["point"],{"x":3,"y":6})
        self.assertEqual(r["objective"],12)
        self.assertEqual(r["children"][0]["parameters"],[9])
        self.assertEqual(r["children"][0]["audit"],"accepted")
        for name in ("bindings","child0","recoveryPoint","recoveryDomain","recoveryCost",
                     "projection","transferBound","original"):
            self.assertIn("host_"+name,r["axioms"])

    def test_multiple_dynamic_blocks(self):
        src = self.src.replace("  solve integer(left, right)", """  solve integer(rate, extra)
    maximize(1, 0)
    eq(1, 1, 2)
    ge(0, 1, 0)
  solve integer(left, right)""").replace("minimize(2, 1)","minimize(rate, 1)").replace(
            "ge(1, 1, demand)","ge(1, 1, demand + extra)")
        r = study(self.raw,src,self.out/"series")
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual(r["children"][1]["parameters"],[2,9])
        self.assertIn("host_child1",r["axioms"])

    def test_reversed_offset(self):
        r = study(self.other,self.offset,self.out/"offset")
        self.assertEqual(r["status"],"instance_checked",r.get("issue"))
        self.assertEqual(r["children"][0]["reply"]["certificate"]["value"],12)
        self.assertEqual(r["objective"],20)

    def test_terminal_certificates(self):
        for status,src in (
                ("infeasible",self.src.replace("1, demand)","1, demand + 90)")),
                ("unbounded",self.src.replace("    ge(1, 0, 3)\n","").replace("    le(0, 1, 31)\n",""))):
            with self.subTest(status=status):
                r = study(self.raw,src,self.out/status)
                self.assertEqual(r["status"],"open")
                self.assertEqual(r["issue"]["classification"],"child_status",r)
                self.assertEqual(r["children"][0]["reply"]["status"],status)
                self.assertEqual(r["children"][0]["audit"],"accepted")
                self.assertNotIn("point",r)

    def test_reject_incomplete_domain_and_suboptimal_recovery(self):
        for label,raw,src in (
                ("omitted",self.raw,self.src.replace("    le(1, 0, 31)\n","")),
                ("subset",self.raw,self.src.replace("ge(1, 0, 3)","ge(1, 0, 4)")),
                ("offset",self.other,self.offset.replace("offset(32)","offset(31)")),
                ("projection",self.other,self.offset.replace("12 - quantity","11 - quantity")),
                ("direction",self.other,self.offset.replace("minimize","maximize"))):
            with self.subTest(label=label):
                r = study(raw,src,self.out/label)
                self.assertEqual(r["children"][0]["audit"],"accepted")
                self.assertEqual(r["status"],"open")
                self.assertEqual(r["issue"]["stage"],"lean",r.get("issue"))
                self.assertNotIn("objective",r)
                if label=="omitted":
                    self.assertEqual(load(self.out/label/"before.json")["output"]["point"],{"x":3,"y":6})

    def test_reply_binding_and_missing_certificate(self):
        for key in ("wrong","missing","suboptimal","boolean"):
            def respond(req,solver):
                reply = dict(schema="orproof.reply.v1",backend="fake",status="optimal",
                             request=req["id"],certificate=dict(point=[4,5],value=13))
                if key=="wrong":
                    reply.update(request="stale")
                if key=="missing":
                    del reply["certificate"]
                if key=="boolean":
                    reply["certificate"]["value"] = True
                return reply
            with self.subTest(key=key),patch("orproof.integer.exchange",respond):
                r = study(self.raw,self.src,self.out/key,action="run")
                self.assertEqual(r["status"],"open")
                self.assertEqual(r["issue"]["stage"],"solver")
                self.assertNotIn("output",r)
                if key=="suboptimal":
                    self.assertNotEqual(r["children"][0]["audit"],"accepted")
                else:
                    self.assertNotIn("audit",r["children"][0])

    def test_external_adapter_and_budget(self):
        exe = self.out/"adapter.py"
        exe.write_text("""#!/usr/bin/env python3
import json,sys,time
req = json.load(sys.stdin)
if req["timeout_ms"]<500:
    time.sleep(2)
print(json.dumps(dict(schema="orproof.reply.v1",request=req["id"],backend="fixture",
                      status="optimal",certificate=dict(point=[3,6],value=12))))
""")
        exe.chmod(0o700)
        r = study(self.raw,self.src,self.out/"budget",action="run",solver=exe,timeout_ms=50)
        self.assertEqual(r["issue"]["classification"],"budget")
        out = self.out/"first"
        r = study(self.raw,self.src,out,action="run",solver=exe)
        self.assertEqual(r["status"],"executed",r.get("issue"))
        self.assertEqual(r,study(self.raw,self.src,self.out/"again",action="run",solver=exe,receipt=out))
        (out/"requests.json").write_text("[]")
        bad = study(self.raw,self.src,self.out/"rejected",action="run",solver=exe,receipt=out)
        self.assertEqual(bad["issue"]["stage"],"replay")
        self.assertEqual(bad["status"],"open")
        self.assertNotIn("output",bad)

    def test_upgrade_from_interval(self):
        old = (ROOT/"examples/p7/audit/dynamic.orp").read_text()
        first = study(self.raw,old,self.out/"previous",action="check")
        r = study(self.raw,self.src,self.out/"after",action="check",previous=self.out/"previous")
        self.assertEqual(r["parent"],first["revision"])
        self.assertIn("integer",r["changed"])
        self.assertIn("recovery",r["changed"])
        r = study(self.raw,self.src,self.out/"fuel",fuel=1)
        self.assertEqual(r["issue"]["classification"],"budget")
        self.assertEqual(r["children"],[])

    def test_bad_model(self):
        for i,src in enumerate((self.src.replace("1, 1, demand","1, demand"),
                                self.src.replace("left, right","left, left"),
                                self.src.replace("1, 1, demand","1, 1, true"))):
            r = study(self.raw,src,self.out/str(i),action="check")
            self.assertEqual(r["status"],"open")
