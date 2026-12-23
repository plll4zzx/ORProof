"""Use the same pinned components across new program sources, models and guarantees."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import family_graph as family
from frontends import compose
from tests.p7.unweighted import PIN, ROOT

EX = ROOT / "examples/p7"
D = EX / "assembly"
BASE = D / "match-task.json"
RATIO = D / "limited-task.json"


class Composition(TestCase):
    def test_routes_and_original_binding(self):
        tasks = [(BASE, "match", "ScalarWhile"), (BASE, "direct", "StackOptimal"),
                 (RATIO, "limited", "ScalarRatio"), (EX/"secondary/task.json", None, "StackRatio")]
        for path, name, entry in tasks:
            _, current, plan = compose.prepare(path, D/(name+".orp") if name else None)
            self.assertEqual(plan["entry"], entry+".lean")
            self.assertEqual(family.scalar_package(current, plan["profile"])[0]["source"]["file"],
                             plan["entry"])
        _, first, a = compose.prepare(BASE)
        _, _, b = compose.prepare(BASE, D/"doubling.orp")
        _, _, c = compose.prepare(RATIO)
        self.assertEqual(a["profile"], b["profile"])
        self.assertEqual(a["goal"]["statement"], b["goal"]["statement"])
        self.assertNotEqual(a["goal"]["obligation"], b["goal"]["obligation"])
        self.assertNotEqual(a["profile"], c["profile"])
        self.assertEqual(a["kit"], c["kit"])
        with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
            family.scalar_package(first, c["profile"])
        with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
            compose.prepare(EX/"priority/task.json")

    def test_composed_sample_and_site_diagnostics(self):
        with TemporaryDirectory(dir=ROOT/".tools" if (ROOT/".tools").exists() else ROOT) as tmp:
            instance = Path(tmp)/"one.json"
            instance.write_text('{"a":1,"b":1}', encoding="utf8")
            args = compose.prepare(BASE, D/"serial.orp", instance)
            row = compose.evaluate(*args)
            self.assertEqual(row["sample"], "execution_error")
            self.assertEqual((row["diagnostic"]["code"], row["line"]), ("E_INVARIANT", 7))
            self.assertEqual(row["typed_family"], "not_run")
            with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                compose.evaluate(*compose.prepare(BASE), approved=row["plan_id"])

    def test_weaker_guarantee_is_strictly_weaker(self):
        _, current, _ = compose.prepare(RATIO)
        losses = 0
        for a, b in product(range(18), repeat=2):
            instance = current.instance.problem.bind(dict(a=a, b=b))
            row = run(current.revision.program, current.analysis, instance)
            self.assertEqual(row["status"], "execution_checked")
            best = max(3*x+y for x, y in product(range(9), repeat=2) if x+y <= a and x <= b)
            point = row["output"]["point"]
            value = 3*point["x"] + point["y"]
            self.assertLessEqual(best, 2*value)
            losses += value < best
        self.assertGreater(losses, 0)
        strict = compose.evaluate(*compose.prepare(BASE, D/"limited.orp"))
        self.assertEqual(strict["sample"], "counterexample")

    def test_fresh_program_cold_replay_and_wrong_parent(self):
        work = ROOT/".tools"
        work.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=work) as tmp:
            program, report = Path(tmp)/"custom.orp", Path(tmp)/"evidence.json"
            program.write_text((D/"direct.orp").read_text(encoding="utf8").replace(
                "DirectAllocation", "OtherOrder").replace("min(a, b)", "min(b, a)"), encoding="utf8")
            args = compose.prepare(BASE, program)
            result = compose.evaluate(*args, baseline=PIN, report=report)
            self.assertEqual(result["typed_family"], "proved")
            self.assertEqual(result["cold"], "identical_single_file")
            self.assertEqual(result["runtime_refinement"], "open")
            again = dict(baseline=PIN, report=report, expect=result["digest"])
            self.assertTrue(compose.evaluate(*args, **again)["replayed"])
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                compose.evaluate(*compose.prepare(D/"doubling-task.json", program), **again)
            with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                compose.evaluate(*args, baseline=PIN, report=report)
            program.write_text((D/"serial.orp").read_text(encoding="utf8"), encoding="utf8")
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                compose.evaluate(*compose.prepare(BASE, program), **again)

    def test_automatic_proofs_and_refusal(self):
        for source, program, expected in (
            (BASE, D/"doubling.orp", "proved"), (BASE, D/"serial.orp", "open"),
            (RATIO, None, "proved"), (EX/"secondary/task.json", None, "proved"),
        ):
            with self.subTest(source=source, program=program):
                row = compose.evaluate(*compose.prepare(source, program), baseline=PIN)
                self.assertEqual(row["typed_family"], expected)
                self.assertEqual(row["instance_proof"], "proved")
                self.assertEqual(row["cold"], "identical_single_file")
                if expected == "open":
                    self.assertFalse(row["dependencies"])
                    self.assertEqual(row["failed_declarations"], ["ORProof.Auto.sourceOptimal"])
                elif program is not None or source == RATIO:
                    self.assertIn("ORProof.Auto.parallelUpdate", row["dependencies"])

    def test_minimize_shortage_cost_with_the_same_kit(self):
        args = compose.prepare(EX/"staffing/task.json")
        plan = args[2]
        self.assertEqual(plan["kit"], compose.prepare(BASE)[2]["kit"])
        self.assertEqual(plan["entry"], "StackOptimal.lean")
        row = compose.evaluate(*args, baseline=PIN)
        self.assertEqual(row["output"]["point"], {"staff": 12})
        self.assertEqual((row["typed_family"], row["instance_proof"]), ("proved", "proved"))
        self.assertEqual(row["cold"], "identical_single_file")
