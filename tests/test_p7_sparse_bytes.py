"""Check the entire sparse theorem, including raw binding and a derived cut."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
import json

from formal import kernel
from orproof import sparse_bytes as sparse
from orproof.packing import digest
from tests.test_p7_packing import MODEL, POINT, cert


class SparseKernel(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        if kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode:
            raise RuntimeError("MPS build failed")

    def test_derived_triangle(self):
        with TemporaryDirectory() as tmp:
            report = sparse.prove(MODEL,POINT,cert(),Path(tmp)/"proof")
            self.assertEqual(report["status"],"kernel_optimal")
            self.assertIn("cut0",report["axioms"])
            self.assertIn("sparseEnd",report["axioms"])

    def test_signed_row_and_rounding(self):
        model = b"""NAME pay
ROWS
 N cost
 G demand
 E total
COLUMNS
 m 'MARKER' 'INTORG'
 x cost 1 demand 2
 x total 1
 y total 1
 m 'MARKER' 'INTEND'
RHS
 r demand 3 total 5
BOUNDS
 UP b x 5
 UP b y 5
ENDATA
"""
        weights = json.dumps(dict(model_sha256=digest(model),scale=2,
                                  weights={"demand":1},triangles=[])).encode()
        with TemporaryDirectory() as tmp:
            result = sparse.prove(model,b"=obj= 3\nx 3\ny 2\n",weights,Path(tmp)/"proof")
            self.assertEqual(result["status"],"kernel_bounds")
            self.assertEqual((result["lower"],result["upper"]),(2,3))

    def test_kernel_rejects_changed_projection_and_cut(self):
        order,*args = sparse.prepare(MODEL,POINT,cert())
        source,names = sparse.generate(MODEL,*args,columns=order)
        # Keep the same raw input. Break each promise separately.
        for old,new in [
            (str(list(MODEL)),str(list(MODEL.replace(b"rhs AC 1",b"rhs AC 2")))),
            ("[(0, 1), (1, 1), (2, 1)]","[(0, 1), (1, 1)]"),
            ("(0,-1)::scale (-1) c0","(0,-2)::scale (-1) c0"),
        ]:
            with self.subTest(old=old[:12]):
                altered = source.replace(old,new)
                self.assertNotEqual(source,altered)
                status,_,log = kernel.audited_module(kernel.ROOT,altered,names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error:",log)
