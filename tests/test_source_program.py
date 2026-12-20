"""The untrusted parser may propose names, never a replacement for the raw text."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from formal.kernel import ROOT, build, check_module, digest, lake
from library import table_program as tp
from library.knapsack import compare
from tests.test_knapsack_proof import DP, PACK, TABLE, program, task


class SourceProof(TestCase):
    @classmethod
    def setUpClass(cls):
        build(ROOT)
        cls.host, cls.search = task(PACK), program(PACK)
        cls.result = compare(TABLE, cls.search, cls.host, PACK, source_text=DP)
        cls.code = tp.structured(TABLE)

    def test_raw_input_and_denotation_share_the_same_derivation(self):
        translated = self.result["structured_program"]
        row = translated["source_check"]
        self.assertEqual(row["status"], "proved", row.get("reason"))
        self.assertEqual(row["runtime_refinement"], "open")
        self.assertEqual(row["source_sha256"], digest(DP))
        self.assertEqual(row["target_sha256"], digest(row["target_source"]))
        self.assertEqual(self.result["certificate"]["scope"]["table_source"], digest(DP))
        self.assertEqual(set(row["axioms"]), set(tp.NAMES + tp.SOURCE_NAMES))
        self.assertNotIn("sorryAx", str(row["axioms"]))
        self.assertEqual(translated["extraction"], "trusted_python")
        self.assertEqual(self.result["trust"]["program_family"], "open")
        text = DP.replace("TablePack", "ReorderedNames").replace("previous", "base")
        text = '# "escaped" \\ not Lean code\n'+text
        alias = tp.check_translation(program(PACK,text), source_text=text)
        self.assertEqual(alias["source_check"]["status"], "proved")
        self.assertNotEqual(alias["source_check"]["source_sha256"], digest(DP))

    def test_kernel_rejects_stale_graph_and_stale_parser_together(self):
        # The host supplies precisely the same valid graph and names each time.
        # Even a successful Extracted.optimal cannot justify FromText.reads.
        original_names = tp._names(DP)
        with patch.object(tp, "_names", return_value=original_names):
            for old, new in (("room] < table", "room] <= table"),
                             ("      update chosen", "    update chosen"),
                             ("used + w[k]", "used + w[i]"),
                             ("  assert used <= capacity\n", ""),
                             ("phase compute", "phase verify"),
                             ("return x = chosen", "return x = table")):
                with self.subTest(old=old):
                    text = DP.replace(old,new)
                    self.assertNotEqual(text, DP)
                    trial = tp._check_source(self.code, text)
                    self.assertEqual(trial["status"], "open")
                    self.assertEqual(trial["reason"], "source_unproved")
                    self.assertNotIn("theorem", trial)

    def test_raw_spelling_alone_cannot_prove_binding_and_uniqueness(self):
        # Canonical spelling is identical but two declarations share one name.
        names = tp._names(DP)
        bad = DP.replace("previous","stride")
        names[5] = names[1]
        with patch.object(tp, "_names", return_value=names):
            row = tp._check_source(self.code, bad)
            self.assertEqual(row["reason"], "source_unproved")
        for text in [DP+"\v", DP+"# "+("a"*4096), DP+"# \u2028return x = table"]:
            with self.subTest(length=len(text)):
                row = tp._check_source(self.code, text)
                self.assertEqual(row["reason"], "unsupported_source")
                self.assertNotIn("target_source",row)
        with patch.object(tp,"lake",side_effect=RuntimeError("down")):
            self.assertEqual(tp._check_source(self.code,DP)["reason"],"backend_unavailable")

    def test_full_report_and_raw_certificate_bind_different_layers(self):
        cert = self.result["certificate"]
        for text in (None, DP+"\n", DP.replace("phase verify", "phase compute")):
            with self.subTest(defined=text is not None), self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
                compare(TABLE,self.search,self.host,PACK,cert,source_text=text)
        forged = deepcopy(self.result)
        forged["structured_program"]["source_check"]["runtime_refinement"] = "proved"
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            compare(TABLE,self.search,self.host,PACK,forged,source_text=DP)

    def test_independent_lean_file_rejects_a_different_original(self):
        with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
            proof = Path(tmp)/"Check.lean"
            raw = Path(tmp)/"submitted.orp"
            tp.export_source_proof(proof, self.result)
            with self.assertRaises(FileExistsError):
                tp.export_source_proof(proof, self.result)
            raw.write_bytes(DP.encode("utf8"))
            run = lake(ROOT, "env", "lean", str(proof.relative_to(ROOT)))
            self.assertEqual(run.returncode, 0, run.stdout[-800:])
            self.assertIn("ORPROOF_AXIOMS FileCheck.optimal",run.stdout)
            raw.write_bytes(DP.replace("room] < table","room] <= table").encode("utf8"))
            run = lake(ROOT, "env", "lean", str(proof.relative_to(ROOT)))
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("FileCheck.same",run.stdout)
            self.assertIn("sorryAx",run.stdout)
            with self.assertRaisesRegex(Diagnostic,"E_REFINEMENT"):
                tp.export_source_proof(Path(tmp)/"fail.lean",dict(status="incomplete"))

    def test_another_grammar_rejects_ambiguity_missing_and_hidden_text(self):
        built = lake(ROOT, "build", "ORProof.SourceWitness")
        self.assertEqual(built.returncode, 0)
        source = r"""import ORProof.SourceWitness
import ORProof.Audit
open ORProof.SourceWitness
def grammar (library : List Nat) : Grammar Unit Nat Nat :=
  ⟨library, fun _ => true, fun _ i => if i < 2 then ["min"] else ["max"], fun i => i+1⟩
theorem good : (grammar [2]).decode "# test\nmax" () = some 3 :=
  (grammar [2]).singleton _ _ (t := 2) rfl ⟨rfl,rfl,rfl⟩
theorem conflict : (grammar [0,1,2]).decode "min" () = none :=
  (grammar [0,1,2]).ambiguous _ _ (t := 0) (u := 1)
    (by simp [grammar]) (by simp [grammar]) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ (by decide)
theorem absent : (grammar [2]).decode "min" () = none := by
  apply Grammar.missing
  intro t mem h
  have e : t = 2 := List.mem_singleton.mp mem
  subst t
  have bad : ["min"] = ["max"] := h.2.2
  contradiction
theorem hidden : clean "# skip\x0bmax\nmin" = false := by rfl
run_cmd ORProof.audit `good
run_cmd ORProof.audit `conflict
run_cmd ORProof.audit `absent
run_cmd ORProof.audit `hidden
"""
        status, _, log = check_module(ROOT, source, ["good","conflict","absent","hidden"])
        self.assertEqual(status, "accepted", log[:900])
