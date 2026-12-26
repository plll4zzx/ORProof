"""The end theorem must mention the original bytes, not only a host Task."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from orproof import mps_optimal as api
from tests.test_p7_packing import MODEL


PRODUCTION = b"""NAME production
OBJSENSE
 MAX
ROWS
 N value
 E budget
 G reserve
COLUMNS
 mark 'MARKER' 'INTORG'
 x value 3 budget 1
 x reserve 1
 y value 1 budget 1
 y reserve 2
 mark 'MARKER' 'INTEND'
RHS
 v budget 5 reserve 7
 v value -4
BOUNDS
 LO b x 1
 UP b x 5
 UP b y 5
ENDATA
"""


class KernelMps(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        build = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        if build.returncode:
            raise RuntimeError(build.stdout[-500:])

    def check(self,raw,point,value,mutate=None):
        source,names = api.generate(raw,dict(point=point,value=value))
        if mutate:
            changed = mutate(source)
            self.assertNotEqual(source,changed)
            source = changed
        return kernel.audited_module(kernel.ROOT,source,names)

    def test_optimal_min(self):
        with TemporaryDirectory() as d:
            report = api.prove(MODEL,dict(point=[1,0,0],value=-1),Path(d)/"proof")
            self.assertEqual(report["status"],"kernel_optimal")
            self.assertIn("endToEnd",report["axioms"])

    def test_max_equality_and_objective_offset(self):
        status,_,log = self.check(PRODUCTION.replace(b"\n",b"\r\n"),[3,2],15)
        self.assertEqual(status,"accepted",log[-800:])

    def test_feasible_but_not_optimal(self):
        status,_,log = self.check(MODEL,[0,0,0],0)
        self.assertNotEqual(status,"accepted")
        self.assertIn("omega",log)

    def test_changed_byte_projection(self):
        altered = MODEL.replace(b"rhs AC 1",b"rhs AC 2")
        status,_,log = self.check(MODEL,[1,0,0],-1,
            lambda s:s.replace(str(list(MODEL)),str(list(altered))))
        self.assertNotEqual(status,"accepted")
        self.assertIn("rfl",log)

    def test_missing_constraint(self):
        relaxed = MODEL.replace(b" L AC\n",b"").replace(b" a AC 1\n",b"").replace(
            b" c AC 1\n",b"").replace(b" rhs AC 1\n",b"")
        status,_,log = self.check(relaxed,[1,0,0],-1)
        self.assertNotEqual(status,"accepted")
        self.assertIn("omega",log)

    def test_wrong_value(self):
        status,_,log = self.check(MODEL,[1,0,0],-2)
        self.assertNotEqual(status,"accepted")
        self.assertIn("error:",log)
