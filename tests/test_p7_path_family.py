"""Audit the family, its fold implementation and an explicit non-greedy case."""
from unittest import TestCase
from formal import kernel
from orproof.sparse_bytes import LIB


class PathFamily(TestCase):
    def test_family(self):
        kernel.build(kernel.ROOT)
        code = (LIB/"SparsePath.lean").read_text(encoding="utf8")
        names = ["ORProof.SparsePath."+n for n in ("correct","implementation","result")]
        code += """
open ORProof.SparsePath
theorem witness : (run [2,3,2]).free = ⟨4,[true,false,true]⟩ := by decide +kernel
theorem emptyCase : (run []).free = ⟨0,[]⟩ := by decide +kernel
"""
        names.extend(["witness","emptyCase"])
        code += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
        status,_,log = kernel.audited_module(kernel.ROOT,code,names)
        self.assertEqual(status,"accepted",log[-1200:])
        bad = code.replace("a.value < b.value","b.value < a.value")
        status,_,log = kernel.audited_module(kernel.ROOT,bad,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("error:",log)
