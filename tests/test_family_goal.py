"""The original declarations, typed formula and candidate proof must agree independently."""
import json
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from core.wire import MODULE
from formal import family_goal, family_graph, kernel
from formal.stack_machine import Encode
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

PRIORITY = ROOT/"examples/p7/priority/task.json"
ROLLING = ROOT/"examples/p7/rolling/five-task.json"


def change(current, role, update):
    docs = dict(current.documents)
    model = json.loads(docs[role])
    update(model)
    docs[role] = json.dumps(model)
    return replace(current, documents=tuple(docs.items()))


def minimum():
    manifest = load(PRIORITY)
    docs = {k:task.source(ROOT, k, v) for k,v in manifest["imports"].items()}
    analysis = json.loads(docs["analysis"])
    observations = analysis["computation"]["observations"]
    analysis["computation"]["observations"] = {"a": observations["a"]}
    model = dict(schema="orproof.problem.v1", params={"a":"Int"},
                 decisions={"x":dict(type="Int", domain=[-7, 7])},
                 assumptions=[["<=", -7, "a"], ["<=", "a", 7]],
                 constraints=[["<=", "a", "x"]], direction="minimize", objective="x")
    docs.update(analysis=json.dumps(analysis), problem=json.dumps(model), instance='{"a":-2}',
                program="program v1\n\nalgorithm Lower() implements host\n  return x = a\n")
    manifest["units"] = dict(parameters={"a":"count"}, decisions={"x":"count"}, objective="count")
    for role,body in docs.items():
        manifest["imports"][role]["sha256"] = kernel.digest(body)
    return task.compile_task(None, manifest, documents=docs), manifest, docs


DIRECT = """namespace ORProof.Minimum
open StackMachine
theorem sourceOptimal : typedGoal := by
  intro a lo hi m
  let f : Frame := {proc := 0, pc := 0, locals := []}
  let s : State := {stack := [f], account := {calls := [1]}}
  have stepDone : ∃ e t, step m s = some (e,t) ∧ t.stack = [] ∧ t.answer = some [[a]] :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨e,t,edge,done,ans⟩ := stepDone
  let r : Report := ⟨[e],[[a]],t.account⟩
  have cert : Certified m r := ⟨s,t,rfl,.cons edge (.nil _),done,ans,rfl⟩
  exact ⟨r,(StackMachine.exact m r).mpr cert,
    ⟨a,rfl,⟨⟨lo,hi⟩,Int.le_refl a⟩,fun _ h => h.2⟩,
    fun other valid => StackMachine.unique cert ((StackMachine.exact m other).mp valid)⟩
theorem checked : check submitted observed = true := by decide +kernel
theorem translation : submitted = encoded := rfl
end ORProof.Minimum
run_cmd ORProof.audit `ORProof.Minimum.sourceOptimal
run_cmd ORProof.audit `ORProof.Minimum.translation
run_cmd ORProof.audit `ORProof.Minimum.checked
"""


class FamilyGoals(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", *family_graph.MODULES).check_returncode()
        cls.priority = task.compile_task(ROOT, load(PRIORITY))
        cls.rolling = task.compile_task(ROOT, load(ROLLING))

    def reject(self, current, reason="ORPROOF_INPUT", mutate=None):
        keys = Encode(current).keys()
        if mutate:
            mutate(keys)
        audit, results = kernel.audited_module, []

        def capture(*args):
            results.append(audit(*args))
            return results[-1]

        with patch.object(kernel, "audited_module", side_effect=capture), patch.object(
                Encode, "keys", return_value=keys), self.assertRaises(Diagnostic) as error:
            family_goal.preview(current)
        (status, _, log), = results
        self.assertNotEqual(status, "accepted")
        self.assertIn(reason, log[:1200])
        self.assertEqual(error.exception.code, "E_BINDING")
        return error.exception.path

    def test_raw_problem_cannot_be_replaced_by_a_weaker_typed_statement(self):
        for path, mutation in [
                ("direction", lambda p:p.update(direction="minimize")),
                ("objective", lambda p:p.update(objective="x")),
                ("constraints/2", lambda p:p["constraints"].pop()),
                ("constraints/0", lambda p:p["constraints"][0].__setitem__(0, "<")),
                ("decisions", lambda p:p["decisions"]["y"].update(domain=[0, 6])),
                ("assumptions/0", lambda p:p["assumptions"].append(["<=", "a", 4]))]:
            with self.subTest(field=path):
                self.assertEqual(self.reject(change(self.priority, "problem", mutation)), "/problem/"+path)

    def test_contract_policy_and_return_layout_are_checked_before_erasure(self):
        for mutation in (lambda c:c.update(actions="fixed"), lambda c:c.update(steps=1),
                         lambda c:c.update(scope="family", stop="solution"),
                         lambda c:c.update(guarantees=[{"kind":"feasible"}])):
            path = self.reject(change(self.priority, "contract", mutation), "invalid family goal")
            self.assertEqual(path, "/contract")
        path = self.reject(self.priority, "parameter order", lambda k:k["parameters"].reverse())
        self.assertEqual(path, "/program/parameters")
        path = self.reject(self.priority, "decision order", lambda k:k["procedures"][0][7][-1][1].reverse())
        self.assertEqual(path, "/program/return")

    def test_vector_domains_empty_and_unbounded_sizes_are_not_specialized_to_the_sample(self):
        preview = family_goal.preview(self.rolling)
        target = preview["optimality"]
        self.assertEqual(preview["family"], "open")
        self.assertIn("Fin p1", target["statement"])
        self.assertIn("∀ (y0 : Nat → Nat)", target["statement"])
        self.assertNotIn("Knapsack", target["statement"])
        self.reject(change(self.rolling, "problem", lambda p:p["objective"].__setitem__(2,"capacity")),
                    "mismatched vector axis")
        self.reject(change(self.rolling, "problem", lambda p:p["decisions"]["x"].update(domain=[0,2])))

    def test_signed_minimum_needs_no_handwritten_goal_or_supplementary_theorem(self):
        current, manifest, docs = minimum()
        goal = family_goal.preview(current)
        idx = current.index()
        ns = "ORProof.Minimum"
        profile = dict(schema="orproof.stack-family.v2", namespace=ns, modules=[], proof=[], target=None,
                       source=dict(file="Direct.lean", sha256=kernel.digest(DIRECT)),
                       context={k:idx[k] for k in family_graph.CONTEXT},
                       imports={k:idx["source_refs"][k]["sha256"] for k in family_graph.IMPORTS},
                       declarations=[ns+"."+k for k in family_graph.ROOTS], links={})
        with TemporaryDirectory() as tmp, patch.object(family_graph, "LIB", Path(tmp)):
            (Path(tmp)/"Direct.lean").write_text(DIRECT, encoding="utf8")
            raw = json.dumps(profile)
            (Path(tmp)/"Direct.json").write_text(raw, encoding="utf8")
            bundle = family_graph.package("Direct.json", kernel.digest(raw))
        proof = task.execute(None, manifest, [], documents=docs, prove=True, cold=True)
        graph = family_graph.graph(bundle, current, proof["execution"], proof["proof"], proof["proof"]["toolchain"])
        self.assertEqual(graph["status"], "proved")
        self.assertEqual(graph["optimality"], goal["optimality"])
        self.assertEqual(proof["proof"]["point"], {"x":-2})
        self.assertEqual({v["kind"] for v in graph["goals"].values() if "family" in v}, set(family_graph.LINKS))
        self.reject(change(current, "problem", lambda p:p["assumptions"].pop()))

    def test_even_an_approved_fragment_must_prove_the_generated_statement(self):
        current, _, _ = minimum()
        keys = Encode(current).keys()
        keys["procedures"][0][7][0][0] = "choose"
        self.reject(current, "non-deterministic instruction", lambda obj:obj.update(keys))
        ns = "ORProof.Minimum"
        source = "import ORProof.FamilyAudit\n" + family_goal.preview(current)["source"].replace(
            "ORProof.FamilyTask", ns)
        source += f"""
namespace {ns}
theorem sourceOptimal : True := trivial
end {ns}
run_cmd ORProof.audit `{ns}.sourceOptimal
run_cmd ORProof.familyAudit `{ns}.sourceStatement `{ns}.sourceOptimal [`{ns}.sourceOptimal]
"""
        status, _, log = kernel.audited_module(kernel.ROOT, source, [ns+".aligned", ns+".sourceOptimal"])
        self.assertNotEqual(status, "accepted")
        self.assertIn("ORPROOF_STATEMENT "+ns+".sourceOptimal", log)

    def test_generate_before_execution_and_bind_revision(self):
        raw = MODULE.read(ROLLING, "/task")
        changes = MODULE.read(ROLLING.with_name("five-forward.json"), "/changes")
        with patch.object(task, "execute", side_effect=AssertionError), patch.object(
                family_graph, "package", side_effect=AssertionError):
            first = family_evidence.preview(raw, None, PIN)
            second = family_evidence.preview(raw, changes, PIN)
        self.assertEqual(first["family"], "open")
        self.assertEqual(first["optimality"]["digest"], second["optimality"]["digest"])
        self.assertNotEqual(first["optimality"]["obligation"], second["optimality"]["obligation"])
        self.assertNotEqual(first["module"], second["module"])
        with self.assertRaises(Diagnostic):
            family_evidence.preview(raw, changes, "0"*64)
