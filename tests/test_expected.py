"""Host statements must be checked even when the candidate proofs are valid Lean."""
import json
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from core.semantics import inspect, lower
from formal import expected, kernel, keyed, semantics
from tests.test_keyed import inputs, receipt
from tests.test_semantics import BASE


class HostTypes(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.KeyedTypes", "ORProof.Expected", "ORProof.Transition", "ORProof.Keyed").check_returncode()

    def test_same_snapshot_does_not_allow_reversing_inclusion(self):
        model = lower(BASE)
        source,names,target = semantics.generate(BASE,model,inspect(BASE,model)["best"],
                                                 comparison=semantics.snapshots.analyze(BASE,BASE))
        wrong = source.replace("Included sourceOld sourceNow", "Included sourceNow sourceOld")
        self.assertNotEqual(wrong,source)
        self.assertEqual(kernel.audited_module(kernel.ROOT,wrong,names)[0],"accepted")
        with patch.object(semantics,"generate",return_value=(wrong,names,target)):
            with self.assertRaisesRegex(Diagnostic,"ORPROOF_STATEMENT oldToNew"):
                semantics.certify(BASE,compare_with=BASE)

    def test_typed_expression_cannot_be_replaced_by_source_reconstruction(self):
        model = lower(BASE)
        source,names,target = semantics.generate(BASE,model,inspect(BASE,model)["best"])
        line = next(x for x in source.splitlines() if x.startswith("def typedNow"))
        wrong = source.replace(line,"def typedNow : Typed := syntaxOf sourceNow")
        self.assertEqual(kernel.audited_module(kernel.ROOT,wrong,names)[0],"accepted")
        with patch.object(semantics,"generate",return_value=(wrong,names,target)):
            with self.assertRaisesRegex(Diagnostic,"ORPROOF_INPUT typedNow"):
                semantics.certify(BASE)

    def test_definitional_equality_does_not_bind_the_declared_origin(self):
        model = lower(BASE)
        best = inspect(BASE,model)["best"]
        text,names,target = semantics.generate(BASE,model,best)
        alias = text.replace("requestedNow : Requested sourceNow", "requestedNow : Requested compiledNow")
        self.assertNotEqual(alias,text)
        self.assertEqual(kernel.audited_module(kernel.ROOT,alias,names)[0],"accepted")
        with patch.object(semantics,"generate",return_value=(alias,names,target)):
            with self.assertRaisesRegex(Diagnostic,"ORPROOF_STATEMENT requestedNow"):
                semantics.certify(BASE)

    def test_jointly_replaced_source_and_proposal_are_held_to_host_bytes(self):
        # The alternative is optimal with the same point and score, in a different unit.
        raw = json.dumps(dict(json.loads(BASE),unit="alternative")).encode()
        ir = lower(raw)
        other = semantics.generate(raw,ir,inspect(raw,ir)["best"])
        self.assertEqual(kernel.audited_module(kernel.ROOT,*other[:2])[0],"accepted")
        with patch.object(semantics,"generate",return_value=other):
            with self.assertRaisesRegex(Diagnostic,"ORPROOF_INPUT"):
                semantics.certify(BASE)

    def test_proposition_weakened_with_all_names_present(self):
        model = lower(BASE)
        source,names,target = semantics.generate(BASE,model,inspect(BASE,model)["best"])
        line = next(x for x in source.splitlines() if x.startswith("theorem requestedNow"))
        wrong = source.replace(line,"theorem requestedNow : True := True.intro")
        self.assertEqual(kernel.audited_module(kernel.ROOT,wrong,names)[0],"accepted")
        with patch.object(semantics,"generate",return_value=(wrong,names,target)):
            with self.assertRaisesRegex(Diagnostic,"E_KERNEL"):
                semantics.certify(BASE)

    def test_all_generated_statements_have_an_independent_demand(self):
        checks = expected.Expectations()
        checks.theorem("mustCheck","True")
        for names in ([], ["other"], ["mustCheck","additional"]):
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                checks.attach("",names)
        checks.require("Semantics","coverage")
        for names in (["mustCheck"], ["mustCheck","ORProof.Semantics.bound"],
                      ["mustCheck","ORProof.Semantics.coverage","ORProof.Semantics.bound"]):
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                checks.attach("",names)

    def test_changed_ir_with_same_values_at_every_point(self):
        pair = inputs("selection")
        r = receipt(*pair)
        ir, values = keyed.reify(r)
        obj = ir["objective"]
        ir["objective"] = ["+",obj[1],None,[obj,["literal","Nat",0,[]]]]
        text = keyed.generate(*pair,ir,values,r["decisions"])
        self.assertEqual(kernel.audited_module(kernel.ROOT,text,keyed.AUDITS)[0],"accepted")
        with patch.object(keyed,"reify",return_value=(ir,values)):
            with self.assertRaisesRegex(Diagnostic,"E_PROOF"):
                keyed.certify(*pair,r["receipt"])
