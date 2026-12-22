"""Cold task reconstruction and exact kernel dependencies for reviewed family proofs."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks import m2_ledger
from core.math import Diagnostic, identity, load
from core.wire import MODULE
from formal import family_graph as family, kernel
from frontends import family_evidence as evidence, task
from tests.p7.unweighted import PIN, ROOT

TASK = ROOT / "examples/p7/rolling"
PROFILE = "RollingFamily.json"
APPROVED = "8cd12d63c77913af690aab2092f3db500166f59b7523b3e92b3afa4e8d502383"
NS = "ORProof.RollingStep."


class FamilyGraph(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = MODULE.read(TASK/"five-task.json", "/task")
        cls.edits = MODULE.read(TASK/"five-forward.json", "/changes")
        cls.args = cls.raw, cls.edits, PIN, PROFILE, APPROVED
        cls.report, cls.digest = evidence.review(*cls.args)

    def test_local_and_typed_proofs_have_distinct_dependencies(self):
        first, _ = self.report["revisions"]
        self.assertEqual(first["status"], "proved")
        self.assertEqual(first["runtime_refinement"], "open")
        self.assertEqual(self.report["acceptance"], "open")
        self.assertEqual(set(first["goals"]), set(task.compile_task(ROOT, load(TASK/"five-task.json")).index()["goal_refs"]))
        self.assertEqual(len(first["goals"]), 65)
        goals = first["goals"].values()
        self.assertEqual({g["kind"] for g in goals if "family" in g},
                         {"termination", "exit_coverage", "budget", "feasibility", "quality"})
        leaves = [leaf for g in goals for leaf in g["local"]]
        self.assertEqual(len(leaves), 27)
        self.assertEqual([x["site"] for x in leaves if x["status"] == "open"], ["/body/8#preserve@4F.17T.19T"])
        proof = self.report["task"]["history"][0]["prior_exit"]
        self.assertEqual(proof["family"], "open")
        self.assertEqual(first["instance_proof"], proof["id"])
        self.assertEqual(len(first["axioms"]), 110)
        self.assertEqual(first["theorem"], NS+"sourceOptimal")
        self.assertEqual(first["optimality"]["scope"], "instance")
        for node in goals:
            if "family" in node:
                name = "contract" if node["kind"] == "budget" else "sourceOptimal"
                self.assertEqual(node["family"]["theorem"], NS+name)
        deps = first["dependencies"]
        self.assertIn(NS+"contract", deps[first["theorem"]])
        self.assertIn(NS+"sourceSum", deps[first["theorem"]])
        self.assertIn(NS+"caller", deps[first["theorem"]])
        self.assertIn(NS+"recover", deps[first["theorem"]])
        self.assertNotIn(NS+"checked", deps[first["theorem"]])
        self.assertEqual(deps[NS+"checked"], [NS+"translation"])

    def test_same_answer_does_not_transfer_theorem(self):
        first, last = self.report["revisions"]
        report = self.report["task"]
        self.assertTrue(report["history"][0]["same_instance_claim"])
        self.assertEqual(report["proof"]["status"], "proved")
        self.assertEqual(first["revision"], last["parent"])
        self.assertEqual(first["optimality"]["statement"], last["optimality"]["statement"])
        self.assertNotEqual(first["optimality"]["obligation"], last["optimality"]["obligation"])
        for key in ("program", "record", "typed", "instance_proof", "module"):
            self.assertNotEqual(first[key], last[key])
        self.assertEqual(last["status"], "open")
        self.assertIn(NS+"caller", last["failed_declarations"])
        self.assertIn(NS+"contract", last["failed_declarations"])
        self.assertIn(NS+"sourceOptimal", last["failed_declarations"])
        self.assertNotIn(NS+"checked", last["failed_declarations"])
        self.assertFalse(any(k in last for k in ("dependencies", "axioms", "theorem")))
        self.assertFalse(any("family" in g for g in last["goals"].values()))

    def test_rehashed_goal_transplant_requires_cold_reconstruction(self):
        forged = deepcopy(self.report)
        forged["revisions"][1]["goals"] = forged["revisions"][0]["goals"]
        with self.assertRaises(Diagnostic):
            evidence.review(*self.args, saved=forged, expected=identity(evidence.SCHEMA, forged))

    def test_binding_and_source_pins_are_external(self):
        with patch.object(evidence, "reconstruct", side_effect=AssertionError):
            for i, replacement in enumerate((self.raw+" ", None, "0"*64, "Other.json", "f"*64)):
                args = list(self.args)
                args[i] = replacement
                with self.subTest(changed=i), self.assertRaises(Diagnostic):
                    evidence.review(*args, saved=self.report, expected=self.digest)
            for name, pin in [(PROFILE, "a"*64), ("../"+PROFILE, APPROVED)]:
                with self.assertRaises(Diagnostic):
                    family.package(name, pin)
            with TemporaryDirectory() as tmp, patch.object(family, "LIB", Path(tmp)):
                (Path(tmp)/PROFILE).write_bytes((ROOT/"library/p7"/PROFILE).read_bytes())
                (Path(tmp)/"KnapsackGoal.lean").write_text("def expected : Prop := True", encoding="utf8")
                with self.assertRaises(Diagnostic):
                    family.package(PROFILE, APPROVED)

    def test_task_cannot_replace_context_or_approved_operator_profile(self):
        profile = family.package(PROFILE, APPROVED)[0]
        index = self.report["task"]["compiled"]
        for key in family.IMPORTS:
            wrong = deepcopy(index)
            wrong["source_refs"][key]["sha256"] = "0"*64
            with self.subTest(role=key), self.assertRaises(Diagnostic):
                family.context(profile, wrong)
        for key in family.CONTEXT:
            with self.subTest(context=key), self.assertRaises(Diagnostic):
                family.context(profile, dict(index, **{key:"changed"}))
        case = load(m2_ledger.REGISTRY)["cases"]["family_graph"]
        args = m2_ledger.command(case, PIN, "out", self.digest)
        for flag, value in (("--profile", PROFILE), ("--profile-pin", APPROVED), ("--expect", self.digest),
                            ("--changes", case["inputs"][1]), ("--baseline", PIN)):
            self.assertEqual(args[args.index(flag)+1], value)

    def test_definitional_equality_cannot_replace_the_expected_statement(self):
        source = """import ORProof.FamilyAudit
def a : Nat := 1
def b : Nat := 1
def expected : Prop := a = 1
theorem candidate : b = 1 := rfl
run_cmd ORProof.audit `candidate
run_cmd ORProof.familyAudit `expected `candidate [`candidate]
"""
        status, _, log = kernel.audited_module(kernel.ROOT, source, ["candidate"])
        self.assertNotEqual(status, "accepted")
        self.assertIn("ORPROOF_STATEMENT candidate", log)

    def test_incomplete_or_duplicated_closure_is_rejected(self):
        profile = family.package(PROFILE, APPROVED)[0]
        lines = [f"ORPROOF_CLOSURE {NS}{k} " for k in family.roots(profile)]
        for bad in (lines[:-1], lines + lines[:1], lines + ["ORPROOF_CLOSURE extra "],
                    [lines[0]+"unknown", *lines[1:]]):
            with self.assertRaises(Diagnostic):
                family.dependencies(profile, "\n".join(bad))
