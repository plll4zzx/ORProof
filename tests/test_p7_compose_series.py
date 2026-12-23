"""Exercise automatic loop composition with a frozen checker and independent tasks."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import family_reuse, kernel
from formal.changes import Study, choice, costs, same
from frontends import compose, compose_series, task
from tests.p7.unweighted import PIN, ROOT

EX = ROOT / "examples/p7"
SEQ = EX / "sequence"
ASSEMBLY = EX / "assembly"


def candidate(name, **options):
    return compose.prepare(SEQ / (name + "-task.json"), **options)


class AutoSeries(TestCase):
    def test_counts_both_branches_and_bad_last_rank(self):
        with TemporaryDirectory(dir=ROOT/".tools") as work:
            instance = Path(work)/"input.json"
            for a, b, iterations, branches in [(0, 0, [], []), (0, 1, [1], []),
                                                (5, 0, [4, 1], [False]), (7, 2, [4, 2, 2], [True, False])]:
                instance.write_text(json.dumps(dict(a=a, b=b)))
                args = candidate("batch", instance=instance)
                _, current, plan = args
                result = compose.evaluate(*args)
                self.assertEqual(result["output"]["point"]["staff"], min(12, a+b))
                self.assertEqual(plan["components"][-1], "StackSequence.lean")
                self.assertIn(("branches", 8), [(s["kind"], s["line"]) for s in plan["sites"]])
                execution = run(current.revision.program, current.analysis, current.instance)
                self.assertEqual([s["iterations"] for s in costs(execution)["loops"]], iterations)
                self.assertEqual([s["taken"] for s in execution["trace"] if s["op"] == "if"], branches)
            bad = Path(work)/"last.orp"
            before, _, after = (SEQ/"queues.orp").read_text().rpartition("decreases 12 - hired")
            bad.write_text(before + "decreases max(1, 12 - hired)" + after)
            instance.write_text('{"a":11,"b":1}')
            report = Path(work)/"invalid.json"
            row = compose.evaluate(*candidate("queues", program=bad, instance=instance), baseline=PIN, report=report)
            self.assertEqual((row["diagnostic"]["code"], row["line"], row["typed_family"]), ("E_RANK", 7, "not_run"))
            self.assertFalse(report.exists())
            instance.write_text('{"a":0,"b":1}')
            self.assertEqual(compose.evaluate(*candidate("short", instance=instance))["sample"], "counterexample")

    def test_nested_loop_cannot_use_consecutive_strategy(self):
        lines = (SEQ/"queues.orp").read_text().splitlines()
        lines[6:8] = ["  " + line for line in lines[6:8]]
        with TemporaryDirectory(dir=ROOT/".tools") as work:
            nested = Path(work)/"nested.orp"
            nested.write_text("\n".join(lines)+"\n")
            with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
                candidate("queues", program=nested)

    def test_batch_checks_membership_environment_and_compiled_library(self):
        version = kernel.build(kernel.ROOT)
        with TemporaryDirectory(dir=kernel.ROOT/".lake") as work:
            batch = compose_series.LibraryBatch(Path(work), dict(tasks=["left", "right"], shared=1))
            code = "import ORProof.Audit\ntheorem Shared.fact : True := trivial\nrun_cmd ORProof.audit `Shared.fact"

            def audit(task_ref, actions="all"):
                batch.audit(family_reuse.Library(), code, ["Shared.fact"], task_ref, version, actions=actions)
                return batch.reused

            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                audit("other")
            self.assertFalse(audit("left"))
            self.assertTrue(audit("right"))
            self.assertFalse(audit("left", "fixed"))
            current = batch.graph[0]["key"]
            compiled, = Path(work).glob("*"+current+".olean")
            compiled.write_bytes(b"changed")
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                audit("right", "fixed")

    def test_distinct_ordered_roots(self):
        roots = [candidate(k) for k in ("batch", "cut")]
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            compose.evaluate_many([roots[0]] * 2)
        plan = compose.evaluate_many(roots)["plan_id"]
        with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
            compose.evaluate_many(roots[::-1], approved=plan)

    def test_share_library_only_and_refuse_reordered_report(self):
        roots = [candidate(k) for k in ("batch", "cut")]
        with TemporaryDirectory(dir=ROOT/".tools") as work:
            report = Path(work)/"batch.json"
            result = compose.evaluate_many(roots, baseline=PIN, report=report)
            self.assertEqual(result["cold"], "identical_single_file")
            first, second = result["items"]
            self.assertEqual([first["typed_family"], second["typed_family"]], ["proved", "proved"])
            self.assertIn("ORProof.Segment.branch", first["dependencies"])
            self.assertNotEqual(first["plan"]["context"]["direction"], second["plan"]["context"]["direction"])
            a, b = first["verification"], second["verification"]
            self.assertEqual(a["library"], b["library"])
            self.assertEqual((a["family_modules"], b["family_modules"]), (2, 1))
            self.assertLess(b["family_source_bytes"], b["cold_family_source_bytes"])
            self.assertGreater(b["local_rechecked"], 0)
            changes = json.loads(report.read_text())["proof"]["changes"]
            library, revision = changes[1]["modules"]
            self.assertEqual(changes[1]["declarations"]["reused"], sorted(library["declarations"]))
            self.assertEqual(changes[1]["declarations"]["rechecked"], sorted(revision["declarations"]))
            self.assertFalse(changes[1]["local"]["reused"])
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                compose.evaluate_many(roots[::-1], baseline=PIN, report=report, expect=result["digest"])

    def test_new_program_and_same_sample_with_failed_proof(self):
        staged = ASSEMBLY/"staged.orp"
        roots = [compose.prepare(ASSEMBLY/(name+"-task.json"), staged) for name in ("match", "limited")]
        roots.extend([candidate("weak"), candidate("repair"), candidate("short")])
        items = compose.evaluate_many(roots, baseline=PIN)["items"]
        self.assertEqual([i["typed_family"] for i in items], ["proved", "proved", "open", "proved", "open"])
        self.assertEqual([i["plan"]["entry"] for i in items[:2]], ["ScalarWhile.lean", "ScalarRatio.lean"])
        self.assertEqual(len({i["verification"]["library"] for i in items}), 1)
        self.assertTrue(all(i["sample"] == "execution_checked" for i in items))
        self.assertTrue(all(i["runtime_refinement"] == "open" for i in items))


class Removal(TestCase):
    def test_delete_only_feasible_action(self):
        manifest = load(ROOT/"examples/tasks/pick-fixed.json")
        docs = {k:task.source(ROOT, k, v) for k, v in manifest["imports"].items()}
        docs["instance"] = json.dumps(dict(n=2, w=[1, 2], v=[1, 2], capacity=1))
        manifest["imports"]["instance"]["sha256"] = kernel.digest(docs["instance"])
        base = task.compile_task(None, manifest, documents=docs)
        change, = load(ROOT/"examples/tasks/pick-delete.json")
        change.update(task=base.task_ref, base=base.id)
        change["edits"][0]["expression"][-1] = ["==", "j", 1]
        altered = base.revise(change)
        warm = Study()
        for current, allowed in ((base, [0]), (altered, [])):
            row, _ = warm.observe(current)
            fresh, _ = Study(cold=True).observe(current)
            self.assertTrue(same(row, fresh))
            selected = choice(row)
            self.assertEqual([e["allowed"] for e in selected["execution"]["trace"] if e["op"] == "choose"], [allowed])
            if allowed:
                self.assertEqual(row["verdict"], "proved")
            else:
                self.assertIsNone(selected["proof"])
                self.assertEqual(selected["execution"]["diagnostic"]["code"], "E_NO_ACTION")
                self.assertEqual(row["verdict"], "failed")
