"""Proof reuse across scalar programs, including rank and invariant failures at exit."""
from itertools import product
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import family_graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

SPARE = ("ScalarWhile.json", "bf0fcaf3196a0754e17b4ac9f41d1a02d77509786399ce1d1dc466b39711fd93")
CENTER = ("CenterWhile.json", "3866b112758b1911f95e351e45e7dc3d332ffe6f8976e2da9b06ef438bdd6664")
THEOREM = "ORProof.Auto.sourceOptimal"


def source(name):
    folder = "center" if name == "center" else "spare"
    return ROOT / "examples/p7" / folder / (name + "-task.json")


def execute(current, **parameters):
    case = current.instance.problem.bind(parameters)
    return run(current.revision.program, current.analysis, case)


def change(name, before, after):
    manifest = load(source(name))
    docs = {key: task.source(ROOT, key, ref) for key, ref in manifest["imports"].items()}
    if docs["program"].count(before) != 1:
        raise AssertionError(before)
    docs["program"] = docs["program"].replace(before, after)
    manifest["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
    return task.compile_task(None, manifest, documents=docs)


EDITS = (
    ("batch", "capacity + 12 <= n", "capacity + 9 <= n", 9, "E_INVARIANT"),
    ("residual", "decreases rest", "decreases max(3, rest)", 3, "E_RANK"),
    ("residual", "invariant 0 <= rest", "invariant 0 < rest", 3, "E_INVARIANT"),
)


class ScalarLoops(TestCase):
    @classmethod
    def setUpClass(cls):
        # Mutation tests call the kernel directly, before family review runs.
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", *family_graph.MODULES).check_returncode()

    def test_unchanged_rules_across_objectives(self):
        a, b = [family_graph.package(*pair)[0] for pair in (SPARE, CENTER)]
        for field in ("proof", "source", "declarations"):
            self.assertEqual(a[field], b[field])
        rows = {}
        for name in ("batch", "residual", "withhold", "center"):
            profile = CENTER if name == "center" else SPARE
            raw = source(name).read_text(encoding="utf8")
            report, digest = family_evidence.review(raw, None, PIN, *profile)
            self.assertEqual(report["task"]["proof"]["status"], "proved")
            self.assertEqual(report["acceptance"], "open")
            row, = report["revisions"]
            rows[name] = row
            self.assertEqual(row["runtime_refinement"], "open")
            if name == "withhold":
                self.assertEqual(row["status"], "open")
                self.assertEqual(row["failed_declarations"], [THEOREM])
                self.assertFalse(any("family" in goal for goal in row["goals"].values()))
                continue
            self.assertEqual(row["status"], "proved")
            deps = row["dependencies"][THEOREM]
            self.assertIn("ORProof.Segment.loopTest", deps)
            for decl in ("whileLoop", "useFact", "useMeasure", "useGuard", "scalarInit"):
                self.assertIn("ORProof.Auto." + decl, deps)
            self.assertEqual("ORProof.Auto.exitBranch" in deps, name != "center")
            self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in row["axioms"].values()))
            if name == "batch":
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    family_evidence.review(source("residual").read_text(encoding="utf8"), None, PIN,
                                           *profile, saved=report, expected=digest)
        for key in ("statement", "contract", "problem"):
            self.assertEqual(len({rows[k]["optimality"][key] for k in ("batch", "residual", "withhold")}), 1)
        self.assertNotEqual(rows["center"]["optimality"]["problem"], rows["batch"]["optimality"]["problem"])
        self.assertEqual(len({r["optimality"]["obligation"] for r in rows.values()}), len(rows))
        self.assertEqual(len({r["typed"] for r in rows.values()}), len(rows))

    def test_guard_invariant_and_final_rank(self):
        bundle = family_graph.package(*SPARE)
        for name, before, after, n, error in EDITS:
            with self.subTest(change=after):
                current = change(name, before, after)
                sample = run(current.revision.program, current.analysis, current.instance)
                self.assertEqual(sample["status"], "execution_checked")
                failed = execute(current, n=n, q=3)
                self.assertEqual(failed["status"], "execution_error")
                self.assertEqual(failed["diagnostic"]["code"], error)
                code = family_graph.generate(bundle, current, sample)
                status, axioms, _ = kernel.audited_module(kernel.ROOT, code, bundle[0]["declarations"])
                self.assertNotEqual(status, "accepted")
                self.assertIn(THEOREM, axioms, status)
                self.assertIn("sorryAx", axioms[THEOREM])
                for decl in ("checked", "translation"):
                    self.assertEqual(axioms["ORProof.Auto." + decl], [])

    def test_spare_by_enumerating_admissible_orders(self):
        first, second, bad = [task.compile_task(ROOT, load(source(name)))
                              for name in ("batch", "residual", "withhold")]
        for n, q in product(range(41), range(5)):
            capacity = next(k for k in range(0, n + 3, 3) if k >= n)
            best = max(x for x in range(3) if x <= q and n+x <= capacity)
            for current in (first, second):
                row = execute(current, n=n, q=q)
                self.assertEqual(row["status"], "execution_checked")
                self.assertEqual(row["output"]["point"]["x"], best, (n, q))
        self.assertEqual(execute(first, n=0, q=1)["counts"]["steps"], 4)
        self.assertEqual(execute(first, n=25, q=3)["counts"]["steps"], 16)
        self.assertEqual(execute(second, n=25, q=3)["counts"]["steps"], 29)
        loss = execute(bad, n=1, q=1)
        self.assertEqual(loss["status"], "counterexample")
        self.assertEqual(loss["output"]["point"]["x"], 0)
        self.assertEqual(loss["violation"], {"rat": [1, 1]})

    def test_signed_endpoints_and_tied_minimizers(self):
        program = task.compile_task(ROOT, load(source("center")))
        for a, b in product((-1000, -10, 0, 1, 91, 96, 1000), repeat=2):
            if a > b:
                continue
            costs = [max(abs(x-a), abs(x-b)) for x in range(97)]
            row = execute(program, a=a, b=b)
            self.assertEqual(row["status"], "execution_checked")
            point = row["output"]["point"]["x"]
            self.assertIn(point, range(97))
            self.assertEqual(costs[point], min(costs), (a, b))
