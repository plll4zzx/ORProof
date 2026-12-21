"""Independent finite oracles for reachable model domain obligations."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, Vector, elaborate, load
from core.problem.definedness import audit, obligations
from formal.kernel import digest
from frontends.task import compile_task, main

ROOT = Path(__file__).resolve().parents[1]
TASKS = ROOT/"examples/tasks"


def check(term, env):
    return [goal.check(env, None) for goal in obligations(term)]


def cli(name, *options):
    buf = StringIO()
    with redirect_stdout(buf):
        code = main(["domains", str(TASKS/(name+".json")), "--root", str(ROOT), *options])
    return code, json.loads(buf.getvalue())


class Domains(TestCase):
    def test_guarded_index_and_divisor(self):
        symbols = dict(n="Nat", i="Int", xs=Vector("n", "Nat"))
        valid = ["and", ["<=", 0, "i"], ["<", "i", "n"]]
        read = ["at", "xs", "i"]
        term = elaborate(["and", valid, ["or", ["==", read, 0],
                                        ["<", ["ceil_div", 4, read], 5]]], symbols)
        goals = list(obligations(term))
        self.assertEqual([g.term.op for g in goals], ["at", "at", "ceil_div"])
        self.assertEqual([[k for k, _ in g.context] for g in goals],
                         [["true"], ["true", "false"], ["true", "false"]])
        for n in range(4):
            for xs in product(range(3), repeat=n):
                for i in range(-1, n+1):
                    env = dict(n=n, xs=xs, i=i)
                    inside = 0 <= i < n
                    divides = inside and xs[i] != 0
                    self.assertEqual(check(term, env), [int(inside), int(divides), int(divides)])
                    self.assertEqual(term.evaluate(env), inside)

    def test_undefined_guard_and_strict_operands(self):
        for expr, code, path in (
            (["or", ["<", ["at", "xs", -1], 0], True], "E_INDEX", "/term/1/1/2"),
            (["and", True, ["==", ["ceil_div", 3, 0], 0]], "E_ZERO", "/term/2/1/2"),
            (["at", "xs", ["ceil_div", 1, 0]], "E_ZERO", "/term/2/2"),
            (["ceil_div", ["at", "xs", 1], 0], "E_INDEX", "/term/1/2"),
            (["sum", "i", ["ceil_div", 0, 0], 1], "E_ZERO", "/term/2/2"),
            (["maximum", "i", 0, 1, ["at", "xs", 1]], "E_INDEX", "/term/4/2"),
            (["maximum", "i", 2, ["at", "xs", "i"], 0], "E_INDEX", "/term/3/2"),
        ):
            term = elaborate(expr, dict(xs=Vector(1, "Nat")))
            for run in (check, type(term).evaluate):
                with self.subTest(expr=expr), self.assertRaises(Diagnostic) as failure:
                    run(term, dict(xs=(1,)))
                self.assertEqual((failure.exception.code, failure.exception.path), (code, path))

    def test_dependent_extent_and_outer_default(self):
        symbols = dict(n="Nat", xs=Vector("n", "Nat"))
        # The size and default see the outer i. Only the body sees the new i.
        term = elaborate(["sum", "i", "n",
                          ["maximum", "i", "i", ["at", "xs", "i"], ["at", "xs", "i"]]], symbols)
        for n in range(6):
            env = dict(n=n, xs=tuple(range(n)))
            self.assertEqual(check(term, env), [1, n, n*(n-1)//2, int(n > 0)])
            self.assertEqual(term.evaluate(env), sum(max(range(i), default=i) for i in range(n)))
        for n in (0, 1, 3):
            bad = ["ceil_div", 1, 0]
            term = elaborate(["maximum", "j", "n", 4 if n else bad, bad if n else 8], symbols)
            self.assertEqual(check(term, dict(n=n)), [1, 0])

    def test_finite_task_coverage(self):
        for name, n, expected in (("schedule", 3, 11), ("pack", 5, 6)):
            compiled = compile_task(ROOT, load(TASKS/(name+".json")))
            result = audit(compiled)
            count = len(list(product((0, 1), repeat=n)))
            self.assertEqual((result["status"], result["family"], result["decisions"]),
                             ("instance_checked", "open", count))
            self.assertEqual(len(result["goals"]), expected)
            reads = [g for g in result["goals"] if g["rule"] == "index"]
            self.assertEqual([g["reached"] for g in reads if g["module"] == "problem"], [n*count]*4)
            self.assertEqual([g["reached"] for g in reads if g["module"] == "contract"],
                             [n, n] if name == "schedule" else [])
            self.assertTrue(all(g["size"] == "n" for g in reads))
            for limits in (dict(limit=count-1), dict(work=1)):
                with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                    audit(compiled, **limits)
        with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
            audit(compile_task(ROOT, load(TASKS/"periods-bc.json")))

    def test_infeasible_point_still_checks_reachable_branch(self):
        manifest = load(TASKS/"schedule.json")
        model = load(ROOT/manifest["imports"]["problem"]["path"])
        last = ["at", "m", ["-", "n", 1]]
        # A successful evaluation at m=(0,0,0) hides the out-of-range read.
        model["constraints"] = [["==", last, 0],
                                ["or", ["==", last, 0], ["==", ["at", "m", "n"], 1]]]
        with TemporaryDirectory(dir=ROOT/".tools" if (ROOT/".tools").exists() else ROOT) as tmp:
            path = Path(tmp)/"model.json"
            text = json.dumps(model)
            path.write_bytes(text.encode())
            manifest["imports"]["problem"] = dict(path=path.relative_to(ROOT).as_posix(), sha256=digest(text))
            compiled = compile_task(ROOT, manifest)
            self.assertTrue(compiled.instance.evaluate(dict(m=[0, 0, 0])).feasible)
            with self.assertRaises(Diagnostic) as failure:
                audit(compiled)
            self.assertEqual((failure.exception.code, failure.exception.path),
                             ("E_INDEX", "/constraints/1/2/1/2"))

    def test_empty_instance_and_truncated_coverage(self):
        manifest = load(TASKS/"schedule.json")
        with TemporaryDirectory(dir=ROOT/".tools" if (ROOT/".tools").exists() else ROOT) as tmp:
            path = Path(tmp)/"instance.json"
            text = json.dumps(dict(n=0, p=[]))
            path.write_bytes(text.encode())
            manifest["imports"]["instance"] = dict(path=path.relative_to(ROOT).as_posix(), sha256=digest(text))
            compiled = compile_task(ROOT, manifest)
            result = audit(compiled)
            self.assertEqual(result["decisions"], 1)
            self.assertEqual([r["reached"] for r in result["goals"] if r["rule"] == "index"], [0]*6)
            self.assertEqual([r["empty"] for r in result["goals"] if "empty" in r],
                             ["default", "zero", "zero", "zero"])
            with patch("core.problem.definedness.decision_domain", return_value=(1, iter(()))):
                with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
                    audit(compiled)

    def test_replay_binds_input_contract_and_revision(self):
        code, result = cli("schedule")
        self.assertEqual(code, 0)
        expected = ("--expect", result["digest"])
        self.assertEqual(cli("schedule", *expected), (0, result))
        edits = ("--changes", str(TASKS/"schedule-changes.json"))
        code, amended = cli("schedule", *edits)
        self.assertEqual(code, 0)
        self.assertEqual(result["goals"], amended["goals"])
        self.assertNotEqual(result["revision_ref"], amended["revision_ref"])
        for name, options in (("schedule", edits), ("schedule-longest", ()), ("pack", ())):
            code, row = cli(name, *options, *expected)
            self.assertEqual((code, row["diagnostic"]["code"]), (1, "E_EVIDENCE"))
        self.assertEqual(cli("schedule", "--prove")[0], 1)
