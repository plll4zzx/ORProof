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
REQUIRED = (*keyed.AUDITS, *keyed.VISITS, *keyed.DOMAINS, "host_reachedDomains",
            "host_termTypes", "host_matchingVisits", "host_allReadsPresent",
            "host_alignedData", "host_decisionBox", "host_sameObservations",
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
    def test_empty_fold_keys_remain_dynamic_under_nested_lookups(self):
        for op, key in (("sum_over",0), ("product_over",1)):
            inner = ["get","a",[op,"i","empty",["get","a","i"]]]
            spec = dict(schema=DYNAMIC, sets=dict(empty=dict(keys=[], order="descending"),
                                                  ids=dict(keys=[0,1], order="ascending")),
                        params=dict(a=["Map","ids","Nat"]), decisions={}, assumptions=[], constraints=[],
                        objective=["get","a",inner], direction="minimize")
            pair = json.dumps(spec), json.dumps(dict(a=[[0,1],[1,0]]))
            r = receipt(*pair)
            result = verify(*pair, r, r["receipt"], optimum=True)["proof"]
            self.assertEqual(result["answer"]["numerator"], key)
            self.assertEqual([(x["fixed"], x["copies"], x["hits"]) for x in result["visits"]],
                             [(None,4,[[key,1]]), (None,1,[[1-key,1]])])

    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.KeyedVisits", "ORProof.KeyedTypes").check_returncode()

    def test_reached_operations_require_valid_operands_in_both_representations(self):
        code = Path(__file__).with_name("KeyedDomain.lean").read_text(encoding="utf8")
        names = ("missingAllowed", "readDenied", "slotDenied", "negativeDenied", "divisorDenied",
                 "guarded", "nested", "suffixSkipped", "earlierRequired", "laterRequired",
                 "emptyProduct", "sumStrict", "zeroProductStrict", "fractionIndexDenied",
                 "fractionDivisorDenied", "fractionDividendDenied")
        code += "".join(f"run_cmd ORProof.audit `{n}\n" for n in names)
        status, audit, log = kernel.audited_module(kernel.ROOT, code, names)
        self.assertEqual(status, "accepted", log)
        self.assertEqual(set(audit), set(names))
        bad = code.replace('(.binary "or" (.lit 1) broken)', '(.binary "or" (.lit 0) broken)')
        self.assertNotEqual(code, bad)
        status, _, log = kernel.audited_module(kernel.ROOT, bad, names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("Replay.lean:",log)

    def test_omitting_dense_domain_fails_the_host_claim(self):
        pair = guarded()
        expected = receipt(*pair)["receipt"]
        backend = kernel.check_module

        def one_sided(root, code, names):
            start = code.index("theorem reachedDomains")
            end = code.index("run_cmd", start)
            body = code[start:end].replace(" ∧ ModelDomain true ir p","").replace(
                "bothDomains sameObservations p hp", "(bothDomains sameObservations p hp).1")
            self.assertNotEqual(body, code[start:end])
            status, axioms, log = backend(root, code[:start]+body+code[end:], names)
            self.assertIn("type mismatch", log)
            return status, axioms, log

        with patch.object(kernel,"check_module",side_effect=one_sided) as check:
            with self.assertRaisesRegex(Diagnostic,"E_PROOF"):
                keyed.certify(*pair, expected)
            check.assert_called_once()

    def test_nested_short_circuits_and_copies_have_source_histograms(self):
        pair = inputs("assignment")
        r = receipt(*pair)
        proof = keyed.certify(*pair, r["receipt"])
        self.assertEqual(proof["visit_counts"], "source_recomputed")
        rows = proof["visits"]
        self.assertEqual((len(rows), sum(row["copies"] for row in rows)), (30, 52))
        self.assertEqual([v["hits"] for v in rows if v["field"] == "capacity"],
                         [[[1,3],[3,3]], [[1,1],[3,1]]])
        self.assertEqual([v["hits"] for v in rows if v["field"] == "cost"],
                         [[[1,3],[2,3],[3,3]]]*2)
        self.assertEqual(rows[0]["copies"], 4)
        path = next(path for path, row in r["reads"].items() if row["source"] == rows[0]["path"])
        next(g for g in r["goals"] if g["path"] == path)["reached"] -= 1
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            keyed.visit_rows(r)

    def test_shadowed_binders_and_strict_key_on_empty_layout(self):
        spec = dict(schema=DYNAMIC, sets=dict(s=dict(keys=[1,2], order="ascending")),
                    params=dict(route=["Map","s","Nat"], price=["Map","s","Nat"]),
                    decisions=dict(x=dict(type="Nat",domain=[1,2])), direction="maximize", assumptions=[],
                    constraints=[["has","price",["get","route","x"]]],
                    objective=["sum_over","i","s",["product_over","i","s",["get","route","i"]]])
        pair = json.dumps(spec),json.dumps(dict(route=[[1,1],[2,2]], price=[]))
        r = receipt(*pair)
        proof = keyed.certify(*pair, r["receipt"])
        first, *rest = proof["visits"]
        self.assertEqual(first["hits"], [[1,1],[2,1]])
        self.assertEqual(first["copies"], 1)
        self.assertEqual([v["bindings"] for v in rest],
                         [[["i",["s",a]],["i",["s",b]]] for a in (1,2) for b in (1,2)])
        self.assertEqual([v["hits"] for v in rest], [[[1,2]],[[2,2]]]*2)

    def test_kernel_rejects_false_read_reports_even_when_the_translation_holds(self):
        for label in ("missing", "binding", "copies", "histogram", "absent"):
            pair = guarded() if label in ("missing", "binding") else inputs("assignment")
            r = receipt(*pair)
            rows = keyed.visit_rows(r)
            if label == "missing":
                self.assertEqual(rows.pop()["hits"], [])
            elif label == "binding":
                rows[0]["bindings"][0][0] = "other"
            elif label == "copies":
                rows[0]["copies"] -= 1
            else:
                target = next(row for row in rows if row["field"] == "capacity")
                target["hits"] = [[1,2],[3,4]] if label == "histogram" else [[1,3],[2,3]]
            module = keyed.generate(*pair,*keyed.reify(r),r["decisions"])
            text = keyed.add_visits(module, rows)
            status, _, log = kernel.audited_module(kernel.ROOT, text, (*keyed.AUDITS, *keyed.VISITS))
            line = next(i for i,s in enumerate(text.splitlines(),1) if s.startswith("theorem matchingVisits"))
            with self.subTest(label=label):
                self.assertNotEqual(status, "accepted")
                self.assertIn(f"Replay.lean:{line}:", log)
                if label == "absent":
                    self.assertIn("checkedKeys src visitData", log)

    def test_both_profiles_and_cold_proof(self):
        for name, count in (("selection",8), ("assignment",9)):
            pair = inputs(name)
            r = receipt(*pair)
            with self.subTest(name=name):
                report = verify(*pair, r, r["receipt"])
                self.assertEqual(set(report["proof"]["axioms"]), set(REQUIRED))
                self.assertEqual(report["proof"]["status"], "proved")
                self.assertEqual(report["proof"]["decisions"], count)
                self.assertEqual(report["proof"]["domains"], dict(theorem="reachedDomains",
                                 scope="all_assignments", source=True, dense=True))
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

    def test_wrong_type_even_if_every_numeric_outcome_agrees(self):
        for edit in ("integer", "rational", "vector", "branch", "literal", "assumption", "predicate"):
            pair = inputs("blend" if edit == "rational" else "selection")
            r = receipt(*pair)
            ir, values = keyed.reify(r, rational=True)
            if edit in ("integer","rational"):
                ir["objective"][1] = "Bool"
            elif edit == "vector":
                def first_global(t):
                    if t[0] == "global":
                        return t
                    return first_global(t[3][0])
                first_global(ir["objective"])[1][1] += 1
            elif edit == "branch":
                ir["constraints"].append(["or","Bool",None,[["literal","Bool",True,[]],
                                                            ["literal","Bool",1,[]]]])
                spec = json.loads(pair[0])
                spec["constraints"].append(True)
                pair = json.dumps(spec),pair[1]
            elif edit == "literal":
                ir["assumptions"][0] = ["literal","Bool",1,[]]
            elif edit == "assumption":
                # This would be true at every decision, but a precondition has no decision environment.
                read = ["at","Nat",None,[["global",["Vec",3,"Nat"],"chosen",[]],["literal","Nat",0,[]]]]
                ir["assumptions"][0] = ["or","Bool",None,[["literal","Bool",True,[]],
                                           ["<=","Bool",None,[read,["literal","Nat",1,[]]]]]]
            else:
                ir["assumptions"][0] = ["literal","Nat",1,[]]
            module = keyed.generate(*pair, ir, values, r["decisions"])
            status, _, log = kernel.audited_module(kernel.ROOT,module,keyed.AUDITS)
            line = next(n for n,s in enumerate(module.splitlines(),1) if s.startswith("theorem termTypes"))
            with self.subTest(edit=edit):
                self.assertNotEqual(status,"accepted")
                self.assertIn(f"Replay.lean:{line}:",log)
                self.assertIn("matchesTypes termKeys ir = true", log)
                # Lean inserts a recovery axiom at the failed declaration. Its audit must fail too.
                self.assertIn("ORPROOF_FORBIDDEN sorryAx", log)
                self.assertEqual(log.count("error:"),2,log)

    def test_lexical_substitutions_preserving_normalized_values_still_change_inputs(self):
        pair = inputs("blend")
        r = receipt(*pair)
        original = keyed.generate
        backend = kernel.check_module
        for edit, name in (("spaces","src"), ("source_pair","src"), ("dense_pair","ir")):
            def changed(problem,data,ir,values,count):
                if edit == "spaces":
                    problem += " "
                elif edit == "source_pair":
                    data = data.replace("[2, 6]", "[1, 3]")
                else:
                    values = dict(values, target={"rat":[4,6]})
                return original(problem,data,ir,values,count)

            def observed(root,module,names):
                status, audit, log = backend(root,module,names)
                self.assertIn("ORPROOF_INPUT "+name,log)
                self.assertEqual(log.count("error:"),1,log)
                return status, audit, log

            with self.subTest(edit=edit), patch.object(keyed,"generate",side_effect=changed), \
                    patch.object(kernel,"check_module",side_effect=observed):
                with self.assertRaisesRegex(Diagnostic,"E_PROOF"):
                    keyed.certify(*pair,r["receipt"],rational=True)
