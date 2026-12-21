"""A successful decision theorem must refer to the actual returned point and source."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from formal import kernel, revision
from formal.isolated import Denied, LeanHost, VECTOR_EXIT
from tests.test_revision import ROOT, compile_task, example, execute


class VectorClaims(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.VectorTask").check_returncode()
        manifest = example("schedule")
        cls.current = compile_task(ROOT, manifest)
        cls.execution = execute(ROOT, manifest, [])["execution"]
        cls.code, cls.names, cls.result = revision.render(cls.current, cls.execution)

    def rejected(self, code, reason):
        self.assertNotEqual(self.code, code)
        # Confirm this change alone still admits every requested proof.
        status, _, log = kernel.audited_module(kernel.ROOT, code, self.names)
        self.assertEqual(status, "accepted", log)
        verify = revision.verifier(include_local=False)
        with patch.object(revision, "render", return_value=(code, self.names, deepcopy(self.result))):
            with self.assertRaisesRegex(Diagnostic, reason):
                verify(self.current, self.execution)

    def test_another_optimal_assignment_cannot_stand_for_returned_output(self):
        self.assertEqual(self.execution["output"]["point"], {"m":[0,1,0]})
        self.rejected(self.code.replace("Exit vectorSource [0,1,0]", "Exit vectorSource [1,0,0]"),
                      "type mismatch")

    def test_definitional_alias_and_weaker_domain(self):
        for name, kind in (("vectorSource","Model"), ("vectorIR","String"), ("vectorUnits","UnitSource")):
            line = next(x for x in self.code.splitlines() if x.startswith("def "+name+" "))
            alias = line.replace("def "+name, "def other")+"\ndef "+name+" : "+kind+" := other"
            with self.subTest(name=name):
                self.rejected(self.code.replace(line,alias), "ORPROOF_INPUT "+name)
        self.rejected(self.code.replace("vectorSource.size = 3","vectorSource.size = 3 + 0"),
                      "ORPROOF_STATEMENT sourceDimension")
        line = next(x for x in self.code.splitlines() if x.startswith("theorem sourceDomain "))
        self.rejected(self.code.replace(line,"theorem sourceDomain : True := True.intro"), "type mismatch")

    def test_claim_and_declaration_edits_do_not_reach_cache(self):
        verify = revision.verifier(include_local=False)
        valid = verify(self.current, self.execution)
        self.assertTrue(VECTOR_EXIT <= valid["axioms"].keys())
        with patch.object(kernel, "build", side_effect=AssertionError):
            for item in ("status","point","cost","runtime","lemma","extra","missing","trust"):
                result, names = deepcopy(self.result), list(self.names)
                if item == "status":
                    result["status"] = "refuted"
                elif item == "point":
                    result["point"]["m"][0] = False
                elif item == "cost":
                    result["benchmark"] = 2
                elif item == "runtime":
                    result["source_check"]["runtime"] = "proved"
                elif item == "lemma":
                    result["lemma"]["revision"] = "another"
                elif item == "extra":
                    names.append("unrequested")
                elif item == "missing":
                    names.remove("sourceReferenceDomain")
                else:
                    result["source_check"]["units"]["physical_meaning"] = "proved"
                with self.subTest(item=item), patch.object(revision,"render",return_value=(self.code,names,result)):
                    with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                        verify(self.current, self.execution)

    def test_old_protocol_and_each_missing_host_claim_are_denied(self):
        host = LeanHost(".", ".", ".", 0)
        host.built.add("ORProof")
        expected = {k for k in VECTOR_EXIT if k.startswith("host_")}
        self.assertEqual(len(expected),10)
        with patch.object(host,"invoke", side_effect=AssertionError):
            for absent in [expected, *({name} for name in expected)]:
                with self.assertRaisesRegex(Denied, "protocol"):
                    host.handle(["check", *sorted(VECTOR_EXIT - absent), "verifiedExit"], self.code)

    def test_refutation_and_proof_bind_separate_contracts(self):
        for name, state in [("pack","proved"),("schedule-longest","refuted")]:
            manifest = example(name)
            c = compile_task(ROOT, manifest)
            result = revision.verifier(cold=True, include_local=False)(c, execute(ROOT, manifest, [])["execution"])
            self.assertEqual(result["status"],state)
            meta = result["source_check"]
            self.assertEqual(set(meta["host_claims"]["inputs"]), {"vectorSource","vectorIR","vectorUnits"})
            self.assertEqual({"host_"+k for k in meta["host_claims"]["statements"]},
                             {k for k in result["axioms"] if k.startswith("host_")})
            self.assertIn("Expected", meta["libraries"])
            self.assertTrue(VECTOR_EXIT <= result["axioms"].keys())
