"""Offline controls for the public assignment demonstration."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from tests.p7 import assignment_demo as demo
from tests.test_p7_point_replay import MODEL, POINT


def fixture():
    lines = ["* fixture", "NAME tiny", "ROWS", " N cost", " E one", " E two"]
    lines += [f" L cap{i}" for i in range(4)]
    lines += ["COLUMNS", " m 'MARKER' 'INTORG'"]
    for prefix, row, coeff in [("h","cost",-1), ("x","one",1), ("y","two",1)]:
        lines += [f" {prefix}{i} {row} 1 cap{i} {coeff}" for i in range(4)]
    lines += [" z cap0 1", " m 'MARKER' 'INTEND'", "RHS", " r one 1 two 1", "BOUNDS"]
    groups = [[f"{c}{i}" for i in range(4)] for c in "hxy"]
    lines += [f" UP b {v} 1" for group in groups for v in group]
    lines += [" UP b z 1", "ENDATA"]
    return ("\n".join(lines)+"\n").encode(), "\n".join(" ".join(g) for g in groups)


class AssignmentDemo(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def test_checked_program(self):
        statement, groups, _ = demo.proof(self.work)
        self.assertEqual(statement.count("single("),12)
        self.assertEqual(statement.count("apart("),21)
        self.assertEqual(len(groups.splitlines()),13)
        self.assertIn("theorem missingConflict()",demo.SOURCE.read_text(encoding="utf8"))

    def test_changed_inputs(self):
        changed = self.work/"changed.orp"
        changed.write_bytes(demo.SOURCE.read_bytes()+b"\n")
        with patch.object(demo,"SOURCE",changed), self.assertRaisesRegex(ValueError,"proof source"):
            demo.manifest()
        name = "markshare2"
        (self.work/(name+".mps.gz")).write_bytes(b"bad")
        with self.assertRaisesRegex(ValueError,"archive drift"):
            demo.read_input(self.work,name,"mps",demo.manifest()["cases"][name]["mps"],False)

    def test_projection_requires_every_channel(self):
        model, groups = fixture()
        point = b"\n=obj= 2\nh0 1\nh1 1\nx0 1\ny1 1\n"
        good = demo.replay(model,point,self.work,groups)
        self.assertEqual(good.returncode,0,good.stderr)
        self.assertIn("apart(e0,e1,p)",good.stdout)
        # The same point remains feasible. Dropping z is unsound if its
        # coefficient is negative, even though its current value is zero.
        bad = demo.replay(model.replace(b"z cap0 1",b"z cap0 -1"),point,self.work,groups)
        self.assertNotEqual(bad.returncode,0)
        self.assertIn("missing activation link",bad.stderr)

    def test_fixed_variable(self):
        model = MODEL.replace("UP b x 1","FX b x 0")
        result = demo.replay(model.encode(),POINT.encode(),self.work)
        self.assertNotEqual(result.returncode,0)
        self.assertIn("upper bound x",result.stderr)

    def test_rounding_is_only_a_proposal(self):
        raw = b"=obj= 115.0000000000012\nx 0.99999999999\n"
        self.assertEqual(demo.rounded_hint(raw),b"=obj= 115\nx 1\n")

    def test_integer_bound_and_signs(self):
        # 2x >= 3, y <= 1. min x-y = 1. The negative residual on y
        # must use its upper bound, even when the row weight is zero.
        model = b"""NAME tiny
ROWS
 N cost
 G need
 L cap
COLUMNS
 m 'MARKER' 'INTORG'
 x cost 1 need 2
 y cost -1 cap 1
 m 'MARKER' 'INTEND'
RHS
 r need 3 cap 1
BOUNDS
 UP b x 4
 UP b y 1
ENDATA
"""
        point = b"=obj= 1\nx 2\ny 1\n"
        good = demo.replay(model,point,self.work,dual="=obj= 2\nneed 1\n")
        self.assertEqual(good.returncode,0,good.stderr)
        self.assertIn("optimality=open scale=2 weighted=1 bound=1 integer_lower=1",good.stdout)
        for w,reason in [("need -1","invalid multiplier"), ("cap 1","invalid multiplier"),
                         ("cost 1","invalid multiplier"), ("missing 1","unknown weighted row")]:
            with self.subTest(w=w):
                bad = demo.replay(model,point,self.work,dual=f"=obj= 2\n{w}\n")
                self.assertNotEqual(bad.returncode,0)
                self.assertIn(reason,bad.stderr)

    def test_pinned_nurse_weights(self):
        weights = demo.nurse_dual()
        self.assertEqual(len(weights.splitlines()),291)
        self.assertTrue(weights.startswith("=obj= 13200\n"))
