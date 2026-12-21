"""Run separately with the pinned bridge package checkouts and Mathlib cache."""
from unittest import TestCase

from checks import vector_order as review
from tests.test_revision import ROOT, example


def prepare(name, changed=False):
    manifest = example(name)
    current = review.compile_task(ROOT, manifest)
    if changed:
        current = current.revise(example(name+"-changes")[0])
    execution = review.run(current.revision.program, current.analysis, current.instance)
    appendix, _ = review.expected(ROOT, manifest, current, execution)
    code, names, _ = review.revision.render(current, execution)
    return code, names, appendix


class KernelOrder(TestCase):
    @classmethod
    def setUpClass(cls):
        review.packages(review.BRIDGE)
        review.kernel.lake(review.kernel.ROOT, "build", "ORProof.Reachability", "ORProof.Named").check_returncode()

    def test_real_mathlib_orders(self):
        for name in ("schedule", "schedule-longest", "pack"):
            code, names, appendix = prepare(name)
            module, required = review.compose(code, names, appendix)
            status, audit, log = review.kernel.audited_module(review.BRIDGE, module, required)
            self.assertEqual(status, "accepted", log[:900])
            self.assertTrue(set(review.THEOREMS) <= audit.keys())
            self.assertIn("ORPROOF_IMPORT Mathlib.Order.Bounds.Basic ", log)

    def test_same_value_does_not_bind_a_different_exit(self):
        code, names, appendix = prepare("schedule")
        for wrong in (prepare("schedule", True)[2], prepare("schedule-longest")[2],
                      appendix.replace("IsLeast", "IsGreatest"),
                      appendix.replace("reviewed.size = 3", "reviewed.size = 4")):
            self.assertNotEqual(wrong, appendix)
            module, required = review.compose(code, names, wrong)
            status, _, log = review.kernel.audited_module(review.BRIDGE, module, required)
            self.assertNotEqual(status, "accepted")
            self.assertIn("error:", log)

    def test_wrong_index_despite_constant_input_values(self):
        code, names, appendix = prepare("schedule")
        data = review.load(ROOT/example("schedule")["imports"]["instance"]["path"])
        self.assertGreater(data["n"], 1)
        self.assertEqual(len(set(data["p"])), 1)
        # Every objective and benchmark would still agree on this instance.
        wrong = appendix.replace('(.get "p" (.var "i"))', '(.get "p" (.lit (0)))')
        self.assertNotEqual(wrong, appendix)
        module, required = review.compose(code, names, wrong)
        status, _, log = review.kernel.audited_module(review.BRIDGE, module, required)
        self.assertNotEqual(status, "accepted")
        self.assertIn("type mismatch", log.lower())
        self.assertIn("originalNames", log)

    def test_weakened_declaration_and_forbidden_dependency(self):
        code, names, appendix = prepare("schedule")
        start = code.index("theorem sourceExit :")
        end = code.index("run_cmd", start)
        for fake in ("theorem sourceExit : True := True.intro\n",
                     code[start:end].split(":=")[0]+":= by sorry\n"):
            module, required = review.compose(code[:start]+fake+code[end:], names, appendix)
            status, _, log = review.kernel.audited_module(review.BRIDGE, module, required)
            self.assertNotEqual(status, "accepted")
            self.assertIn("ORPROOF_FORBIDDEN" if "sorry" in fake else "type mismatch", log)
