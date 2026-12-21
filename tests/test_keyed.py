"""Source keys and elaborated vector terms meet only at the kernel comparison."""
from copy import deepcopy
import json
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from checks.keyed import SCHEMA, verify
from core.finite import DYNAMIC, REPORT_SCHEMA, expand
from core.math import Diagnostic, identity
from formal import kernel, keyed
from tests.test_backend_gate import FAULTS, simulated

ROOT = Path(__file__).resolve().parents[1]/"examples/finite"
REQUIRED = (*keyed.AUDITS, "host_alignedData", "host_decisionBox", "host_sameObservations",
            "host_pointwiseTranslation")


def inputs(name):
    return tuple((ROOT/(name+suffix+".json")).read_bytes().decode() for suffix in ("","-data"))


def receipt(problem, data):
    result = expand(json.loads(problem), json.loads(data))
    result["inputs"] = list(map(kernel.digest, (problem, data)))
    return dict(result, receipt=identity(REPORT_SCHEMA, result))


def guarded():
    # Positive and negative scalars, a skipped division, a missing key after
    # a decisive first element, an empty product and nested binder shadowing.
    spec = dict(schema=DYNAMIC, sets=dict(s=dict(keys=[1,3], order="descending"),
                                         empty=dict(keys=[], order="ascending")),
                params=dict(price=["Map","s","Int"]),
                decisions=dict(x=dict(type="Nat", domain=[0,1]), y=dict(type="Int", domain=[-1,0])),
                direction="minimize", assumptions=[["exists","i","s",["==",["get","price","i"],-2]]],
                constraints=[False, ["or", ["==","x",0], ["==",["ceil_div",2,"x"],2]],
                             ["forall","i","s",["exists","i","s",["==","i",1]]]],
                objective=["+", "y", ["product_over","i","empty",["get","price","i"]]])
    return json.dumps(spec), json.dumps(dict(price=[[3,-2]]))


class KeyedTranslation(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.Keyed").check_returncode()

    def test_both_profiles_and_cold_proof(self):
        for name, count in (("selection",8), ("assignment",9)):
            pair = inputs(name)
            r = receipt(*pair)
            with self.subTest(name=name):
                report = verify(*pair, r, r["receipt"])
                self.assertEqual(set(report["proof"]["axioms"]), set(REQUIRED))
                self.assertEqual(report["proof"]["status"], "proved")
                self.assertEqual(report["proof"]["decisions"], count)
                self.assertEqual(report["comparison"]["feasible"], 2)
                self.assertEqual(report["proof"]["family"], "open")
                self.assertEqual(verify(*pair, r, r["receipt"], saved=report, pin=report["id"]), report)

    def test_empty_product_skips_and_shadowing(self):
        pair = guarded()
        r = receipt(*pair)
        report = verify(*pair, r, r["receipt"])
        self.assertEqual(report["proof"]["decisions"], 4)
        self.assertEqual(report["comparison"]["feasible"], 0)
        del report["id"]
        report["proof"]["family"] = "proved"
        report["id"] = identity(SCHEMA, report)
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            verify(*pair, r, r["receipt"], saved=report, pin=report["id"])

    def test_kernel_rejects_wrong_layout_domain_and_infeasible_changes(self):
        for edit in ("layout", "parameter", "domain", "missing", "flags", "cost", "direction"):
            pair = inputs("selection") if edit in ("layout","parameter") else guarded()
            r = receipt(*pair)
            ir, values = keyed.reify(r)
            if edit == "layout":
                ir["layouts"]["price"]["keys"].reverse()
            elif edit == "parameter":
                values["price"] = [0,5]
            elif edit == "domain":
                ir["decisions"]["x"]["domain"][1] = 0
            elif edit == "missing":
                # Both sides being undefined does not satisfy pointwise translation.
                spec = json.loads(pair[0])
                spec["objective"] = ["get","price",1]
                pair = json.dumps(spec),pair[1]
                ir["objective"] = ["at","Int",None,[["global",["Vec",1,"Int"],"price",[]],
                                                     ["literal","Nat",1,[]]]]
            elif edit == "flags":
                ir["constraints"][1] = ["literal","Bool",False,[]]
            elif edit == "cost":
                ir["objective"] = ["literal","Nat",0,[]]
            else:
                ir["direction"] = "maximize"
            module = keyed.generate(*pair, ir, values, r["decisions"])
            status, _, log = kernel.audited_module(kernel.ROOT, module, keyed.AUDITS)
            with self.subTest(edit=edit):
                self.assertNotEqual(status, "accepted")
                self.assertIn("false", log)

    def test_stale_inputs_and_unavailable_profiles(self):
        pair = inputs("selection")
        r = receipt(*pair)
        changed = deepcopy(r)
        del changed["receipt"]
        changed["decisions"] = 1
        changed["receipt"] = identity(REPORT_SCHEMA, changed)
        with patch.object(kernel, "build", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                verify(*pair, changed, changed["receipt"])
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                verify(pair[0]+" ", pair[1], r, r["receipt"])
            spec = json.loads(pair[0])
            spec["objective"] = {"rat":[1,3]}
            altered = json.dumps(spec),pair[1]
            other = receipt(*altered)
            with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
                verify(*altered, other, other["receipt"])
            spec["objective"] = 0
            spec["decisions"]["chosen"]["domain"][1] = 6
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                keyed.certify(json.dumps(spec),pair[1],r["receipt"])

    def test_incomplete_kernel_transcript_cannot_prove_translation(self):
        pair = guarded()
        r = receipt(*pair)
        for fault in FAULTS:
            with self.subTest(fault=fault), patch.object(kernel, "build", return_value="test"), \
                    patch.object(kernel, "lake") as build, \
                    patch.object(kernel, "check_module", return_value=simulated(REQUIRED, fault)) as runner:
                build.return_value.returncode = 0
                with self.assertRaisesRegex(Diagnostic, "E_PROOF"):
                    verify(*pair, r, r["receipt"])
                runner.assert_called_once()
