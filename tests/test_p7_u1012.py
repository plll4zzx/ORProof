"""Boundary checks for cost recording, original rows and frozen control inputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from core.math import load
from orproof.binary import audit
from orproof.driver import study
from tests.p7 import u12

MPS = b"""NAME demo
ROWS
 N price
 G need
COLUMNS
 mark 'MARKER' 'INTORG'
 x price 1
 x need 1
 finish 'MARKER' 'INTEND'
RHS
 b need 1
BOUNDS
 UP bounds x 1
ENDATA
"""
POINT = dict(cover=True,rows=1,point=[True],indices=[0],width=1,lower=1,upper=1)


class Controls(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)

    def test_interrupted(self):
        # Resolution and compilation are separately timed, including the call
        # that was interrupted. Exercise the boundary on each side.
        for target, expected in [("modules.resolve",1), ("Profile.compile",2)]:
            with self.subTest(target=target):
                out = self.base/target
                with patch("orproof.driver."+target,side_effect=KeyboardInterrupt) as stop:
                    with self.assertRaises(KeyboardInterrupt):
                        study(None,"program v1",out,action="lemmas")
                    stop.assert_called_once()
                cost = load(out/"cost.json")
                self.assertEqual(cost["status"],"interrupted")
                self.assertEqual(cost["calls"]["compile"],expected)
                self.assertEqual(sum(cost["exclusive_ns"].values()),cost["elapsed_ns"])
                with self.assertRaises(FileExistsError):
                    study(None,"",out)

    def test_solver_timeout(self):
        raw = u12.draw(31)
        out = self.base/"session"
        with patch("orproof.integer.exchange",side_effect=TimeoutError("timeout")):
            result = study(raw,u12.construct(raw),out,timeout_ms=50)
        cost = load(out/"cost.json")
        self.assertEqual(cost["status"],"open")
        self.assertEqual(cost["issue"]["classification"],"budget")
        self.assertEqual(cost["budgets"]["timeout_ms"],50)
        self.assertEqual(cost["calls"]["solver"],1)
        self.assertEqual(cost["prefix_steps"],[result["children"][0]["prefix_steps"]])
        self.assertIsNone(cost["research_ns"])

    def test_binary_reject(self):
        for i,(raw,changes) in enumerate([
            (MPS,dict(lower=2)),(MPS,dict(upper=0,point=[False])),
            (MPS.replace(b"x need 1",b"x need 1\n x need 1"),{}),
            (MPS.replace(b"UP bounds x 1",b"UP bounds x 2"),{}),
            (MPS.replace(b"b need 1",b"b need 2"),{})]):
            with self.subTest(i=i):
                folder = self.base/str(i)
                folder.mkdir()
                self.assertNotEqual(audit(raw,dict(POINT,**changes),folder)["status"],"accepted")

    def test_binary(self):
        self.assertEqual(audit(MPS,POINT,self.base)["status"],"accepted")
        packing = MPS.replace(b"G need",b"L need").replace(b"x price 1",b"x price -1")
        p = dict(POINT,cover=False,indices=[],upper=-1,lower=-1)
        self.assertEqual(audit(packing,p,self.base)["status"],"accepted")
        self.assertNotEqual(audit(packing,dict(p,width=2,lower=0),self.base)["status"],"accepted")

    def test_freeze(self):
        with self.assertRaisesRegex(ValueError,"changed freeze"):
            u12.run(dict(u12.freeze(),inventory="stale"),11,self.base/"trial")

    def test_task_only(self):
        raw = u12.draw(37)
        out = self.base/"draw"
        with patch.object(u12,"KNOWN",{}):
            row = u12.trial("C","draw",raw,out,None)
        self.assertEqual(row["status"],"checked",row["issue"])
        self.assertEqual(row["agent"],"not_run")
        self.assertIn("scripted_research",load(out/"cost.json")["exclusive_ns"])
        self.assertNotIn("elapsed_ns",load(out/"session/report.json"))
        with self.assertRaisesRegex(ValueError,"changed trial input"):
            u12.trial("C","draw",u12.draw(17),self.base/"other",out)
