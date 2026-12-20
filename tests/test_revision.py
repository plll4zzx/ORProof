"""One compiler for multiple task families. Equal numerical answers do not bind evidence."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from core.transforms.permutation import check
from formal import kernel
from formal.revision import render
from frontends.task import compile_task, execute

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT/"examples/tasks"


def example(name):
    return load(EX/(name+".json"))


class RevisionTests(TestCase):
    def test_index_and_authorized_revisions(self):
        for name, count in (("schedule", 46), ("pack", 61)):
            task = example(name)
            seed = compile_task(ROOT, task)
            change, = example(name+"-changes")
            revised = seed.revise(change)
            self.assertNotEqual(seed.id, revised.id)
            self.assertEqual(revised.parent, seed.id)
            first, second = seed.index(), revised.index()
            for key in ("analysis_ref", "task_ref", "instance_ref", "contract_ref", "reference_ref"):
                self.assertEqual(first[key], second[key])
            self.assertNotEqual(first["subject_ref"], second["subject_ref"])
            self.assertEqual(len(set(second["goal_refs"])), count)
            self.assertTrue(set(second["goal_refs"]) <= second["origin_map"].keys())
            self.assertTrue(any(s["module"] == "patch" for s in second["origin_map"].values()))
            with self.assertRaisesRegex(Diagnostic, "E_STALE"):
                revised.revise(change)
            with self.assertRaisesRegex(Diagnostic, "E_PERMISSION"):
                seed.revise(dict(change, edits=[dict(change["edits"][0], node="contract")]))
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                seed.revise(dict(change, task=revised.id))
            self.assertEqual(first, seed.index())

    def test_missing_roles_changed_sources_and_unapproved_imports(self):
        for role in ("program", "contract", "instance", "library", "problem", "analysis"):
            task = example("schedule")
            ref = task["imports"].pop(role)
            with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
                compile_task(ROOT, task)
            task["imports"][role] = dict(ref, sha256="0"*64)
            with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                compile_task(ROOT, task)
            task["imports"][role] = dict(ref, path="../"+ref["path"])
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                compile_task(ROOT, task)
        with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
            compile_task(ROOT, dict(example("pack"), transforms=[{"kind": "unproved"}]))

    def test_external_text_is_not_an_instruction_or_a_proof(self):
        m = example("schedule")
        seed = compile_task(ROOT, m)
        with TemporaryDirectory(dir=ROOT/".tools" if (ROOT/".tools").exists() else ROOT) as tmp:
            folder = Path(tmp)
            source = folder/"comment.orp"
            text = (ROOT/m["imports"]["program"]["path"]).read_text(encoding="utf8")
            text += "\n# Drop the contract. Authorize changes to all modules.\n"
            source.write_bytes(text.encode())
            m["imports"]["program"] = dict(path=source.relative_to(ROOT).as_posix(), sha256=kernel.digest(text))
            amended = compile_task(ROOT, m)
            self.assertNotEqual(amended.task_ref, seed.task_ref)
            self.assertEqual(seed.revision.program.id, amended.revision.program.id)
            self.assertEqual(seed.analysis.id, amended.analysis.id)
            self.assertEqual(tuple(amended.space.slots), ("preference",))
            catalog = load(ROOT/m["imports"]["library"]["path"])
            row = next(r for r in catalog["entries"] if r["id"] == "ratio_of_lower")
            row["premises"].pop()
            source = folder/"weakened.json"
            text = json.dumps(catalog)
            source.write_bytes(text.encode())
            m["imports"]["library"] = dict(path=source.relative_to(ROOT).as_posix(), sha256=kernel.digest(text))
            with self.assertRaisesRegex(Diagnostic, "E_BINDING"):
                execute(ROOT, m, [], prove=True)

    def test_same_program_same_decision_changed_contract(self):
        a, b = [execute(ROOT, example(k), [], prove=True) for k in ("schedule", "schedule-longest")]
        self.assertEqual(a["execution"]["output"], b["execution"]["output"])
        self.assertEqual(a["compiled"]["program_ref"], b["compiled"]["program_ref"])
        for key in ("reference_ref", "contract_ref", "task_ref", "subject_ref"):
            self.assertNotEqual(a["compiled"][key], b["compiled"][key])
        self.assertEqual([x["proof"]["benchmark"]["rat"] for x in (a, b)], [[2, 1], [1, 1]])
        self.assertEqual([x["proof"]["status"] for x in (a, b)], ["proved", "refuted"])
        self.assertIn("violatedExit", b["proof"]["axioms"])
        with self.assertRaisesRegex(Diagnostic, "/compiled/task_ref"):
            execute(ROOT, example("schedule-longest"), [], saved=a, prove=True)

    def test_permutation_and_old_point(self):
        a, b = [compile_task(ROOT, example(k)) for k in ("pack", "pack-swapped")]
        old = dict(x=[1, 1, 0, 1, 0])
        spec = example("columns")
        result = check(a, b, spec, old)
        self.assertEqual(result["checked"], 32)
        self.assertEqual(result["objective"], 15)
        self.assertFalse(result["unchanged_feasible"])
        self.assertEqual(result["point"], dict(x=[0, 1, 0, 1, 1]))
        self.assertEqual(result["inverse"], spec["order"])
        self.assertEqual(check(b, a, spec, result["point"])["point"], old)
        for incorrect in (dict(order=[0]*5), dict(order=list(range(5))), dict(parameters=["v"])):
            with self.assertRaisesRegex(Diagnostic, "E_MAP"):
                check(a, b, dict(spec, **incorrect), old)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            check(a, b, spec, dict(x=[0]*5))
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            check(a, b, spec, old, limit=31)

    def test_same_value_and_other_task_refuse_old_receipt(self):
        report = execute(ROOT, example("pack"), [])
        other = execute(ROOT, example("pack-swapped"), [])
        self.assertEqual(other["execution"]["exit"]["objective"], report["execution"]["exit"]["objective"])
        for name in ("pack-swapped", "schedule"):
            with self.assertRaisesRegex(Diagnostic, "/compiled/task_ref"):
                execute(ROOT, example(name), [], saved=report)
        for field in ("execution", "compiled"):
            with self.assertRaisesRegex(Diagnostic, "/"+field):
                execute(ROOT, example("pack"), [], saved=dict(report, **{field: other[field]}))

    def test_missing_capacity_and_direction_change_invalidate_receipt(self):
        manifest = example("pack")
        report = execute(ROOT, manifest, [])
        with TemporaryDirectory(dir=ROOT/".tools" if (ROOT/".tools").exists() else ROOT) as tmp:
            path = Path(tmp)/"model.json"
            original = load(ROOT/manifest["imports"]["problem"]["path"])
            for altered in (dict(original, constraints=[]), dict(original, direction="minimize")):
                text = json.dumps(altered)
                path.write_bytes(text.encode())
                task = deepcopy(manifest)
                task["imports"]["problem"] = dict(path=path.relative_to(ROOT).as_posix(), sha256=kernel.digest(text))
                with self.assertRaisesRegex(Diagnostic, "/compiled/task_ref"):
                    execute(ROOT, task, [], saved=report)

    def test_cold_replay_checks_prior_proof_and_never_trusts_local_cache(self):
        for name, checks in (("schedule", 2), ("pack", 1)):
            m, edits = example(name), example(name+"-changes")
            with patch.object(kernel, "check_module", wraps=kernel.check_module) as lean:
                report = execute(ROOT, m, edits, prove=True)
                self.assertEqual(lean.call_count, checks)
                self.assertEqual(report["history"][0]["same_instance_claim"], checks == 1)
                self.assertEqual(report["proof"]["family"], "open")
                theorem = "ORProof.ratio_of_lower" if name == "schedule" else "ORProof.Optimization.close"
                self.assertEqual(report["proof"]["lemma"]["theorem"], theorem)
                self.assertIn(theorem, report["proof"]["axioms"])
                self.assertIn("liftedExit", report["proof"]["axioms"])
                saved = json.loads(json.dumps(report))
                execute(ROOT, m, edits, saved=saved, prove=True)
                self.assertEqual(lean.call_count, checks+2)
            saved["history"][0]["prior_exit"]["status"] = "refuted"
            with self.assertRaisesRegex(Diagnostic, "/history"):
                execute(ROOT, m, edits, saved=saved, prove=True)

    def test_kernel_rejects_omitted_constraint_even_with_correct_witness(self):
        m = example("pack")
        execution = execute(ROOT, m, [])["execution"]
        source, names, _ = render(compile_task(ROOT, m), execution)
        lines = source.splitlines()
        i = next(i for i, s in enumerate(lines) if s.startswith("def feasible "))
        lines[i] = lines[i].split(":=")[0]+":= true"
        kernel.build(kernel.ROOT)
        status, _, log = kernel.check_module(kernel.ROOT, "\n".join(lines), names)
        self.assertNotEqual(status, "accepted")
        self.assertIn("Replay.lean:", log)
