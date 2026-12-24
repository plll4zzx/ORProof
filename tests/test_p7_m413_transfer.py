from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import m413_mps as pilot
from tests.p7.m413 import program, regroup, native

RAW = b"""NAME two
ROWS
 N obj
 G demand
 L cap
COLUMNS
 M1 'MARKER' 'INTORG'
 x obj 1 demand 1
 x cap 1
 M2 'MARKER' 'INTEND'
RHS
 b demand 1 cap 1
BOUNDS
 UP b x 1
ENDATA
"""


class TransferTests(TestCase):
    @classmethod
    def setUpClass(cls):
        pilot.prior.m4_challenge.build()
        kernel.lake(kernel.ROOT,"build","ORProof.Mps").check_returncode()

    def test_raw_mps_row_identity(self):
        plan = dict(score=1,cap=1,offset=1,nested=True,lanes=1)
        with TemporaryDirectory() as root:
            out = Path(root)/"new"
            receipt = pilot.trial(RAW,plan,out)
            self.assertEqual(receipt["status"],"accepted",receipt.get("reason",""))
            self.assertIn("transferred",receipt["axioms"])
            # The old point is still feasible for a weaker demand.
            # A fresh original-cost certificate alone must not license the old trace.
            task = regroup(pilot.miplib.parse(RAW),plan["cap"])
            engine = native.Native(program(plan))
            run = native.execute(task,engine)
            changed = RAW.replace(b"b demand 1",b"b demand 0")
            code,names = pilot.certificate(changed,task,plan,run,native.reference(engine,run))
            status,_,log = kernel.audited_module(kernel.ROOT,code,names)
            self.assertNotEqual(status,"accepted")
            self.assertIn("ORPROOF_AXIOMS RawTask.feasibleCost",log)
            self.assertIn("transferred",log)
