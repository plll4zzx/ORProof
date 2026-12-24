"""Local reviewed-module controls. Mutants never alter a checked-in proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from tests.p7 import m415_package as pkg


class Packages(unittest.TestCase):
    def setUp(self):
        self.base = pkg.BASE
        self.data = self.base.parents[1]/"examples/p7/audit"
        self.raw = (self.data/"residual.json").read_bytes()
        self.modules = [self.base/name for name in ("Residual.lean","ResidualProof.lean","ResidualLemma.lean")]
        self.interface = self.base/"ResidualGoal.lean"
        self.args = self.raw,self.modules,[3,6],12

    def submit(self,args,interface=None):
        scope,_,_ = pkg.prepare(*args,interface=interface)
        pin = pkg.identity(pkg.SCHEMA,scope)
        with TemporaryDirectory() as tmp:
            return pkg.replay(*args,pin,Path(tmp)/"result",interface=interface)

    def test_dynamic_recovery_and_extension(self):
        report = self.submit(self.args,self.interface)
        self.assertEqual(report["status"],"accepted")
        self.assertIn("host_extensionProof",report["axioms"])
        self.assertIn("host_checkedOriginal",report["axioms"])
        self.assertEqual(report["family"],"open")

    def test_lemma_without_solver(self):
        args = self.raw,self.modules[::2],None,None
        report = self.submit(args,self.interface)
        self.assertEqual(report["status"],"accepted")
        self.assertEqual(set(report["axioms"]),{"extensionProof","host_extensionProof"})
        self.assertIsNone(report["scope"]["point"])
        # The original lemma no longer follows after the demand changes.
        changed = (self.raw.replace(b'"rhs":9',b'"rhs":8'),*args[1:])
        self.assertNotEqual(self.submit(changed,self.interface)["status"],"accepted")
        with self.assertRaisesRegex(ValueError,"task requirement"):
            pkg.prepare(*args)

    def test_chain_maximization(self):
        args = ((self.data/"complement.json").read_bytes(),
                [self.modules[0],self.base/"ComplementProof.lean"],[8],20)
        self.assertEqual(self.submit(args)["status"],"accepted")

    def test_reject_stale_identity(self):
        scope,_,_ = pkg.prepare(*self.args,interface=self.interface)
        pin = pkg.identity(pkg.SCHEMA,scope)
        for args in ((self.raw.replace(b"units",b"items"),*self.args[1:]),
                     (self.raw,self.modules[::-1],[3,6],12),
                     (self.raw,self.modules,[3,7],12),
                     (self.raw,self.modules,[3,6],13)):
            with TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError,"changed"):
                pkg.replay(*args,pin,Path(tmp)/"stale",interface=self.interface)

    def test_reject_wrong_claim_even_with_fresh_pin(self):
        for point,value in (([3,7],12),([3,6],13)):
            report = self.submit((self.raw,self.modules,point,value),self.interface)
            self.assertNotEqual(report["status"],"accepted")

    def test_kernel_rejects_bad_modules(self):
        scope,source,_ = pkg.prepare(*self.args,interface=self.interface)
        # Exercise the frozen kernel even when no previous pin is available.
        for old,new in (
            ("fun y => [s.point,y]","fun y => [y,s.point]"),
            ("demand ≤ x + y","demand < x + y"),
            ("theorem enough","theorem otherName"),
            ("theorem extensionProof : requirement target := by",
             "theorem extensionProof : True := by"),
            ("theorem extensionProof : requirement target := by",
             "axiom unsound : requirement target\ntheorem extensionProof : requirement target := by\n  exact unsound"),
        ):
            with self.subTest(change=new):
                self.assertIn(old,source)
                mutant = source.replace(old,new,1)
                if new.endswith("True := by") or new.endswith("exact unsound"):
                    before,after = mutant.split(new,1)
                    mutant = before+new+("\n  trivial" if "True" in new else "")+"\n"+after[after.index("theorem checkedOriginal"):]
                status,_,_ = pkg.kernel.audited_module(pkg.kernel.ROOT,mutant,scope["declarations"])
                self.assertNotEqual(status,"accepted")
