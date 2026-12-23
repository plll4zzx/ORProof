"""Simultaneous scalar updates must read one incoming frame."""
from itertools import product
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import family_graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

BASE = ROOT / "examples/p7/assembly"
PROFILE = ("Assembly.json", "bcc3e2f988061a056885d88beac447f827ad9b6c0536450f7e45f6e5fc89764a")
THEOREM = "ORProof.Auto.sourceOptimal"


def source(name):
    return BASE / (name + "-task.json")


def execute(current, a, b):
    return run(current.revision.program, current.analysis, current.instance.problem.bind(dict(a=a, b=b)))


def replace_update(before, after):
    manifest = load(source("match"))
    docs = {key: task.source(ROOT, key, ref) for key, ref in manifest["imports"].items()}
    if docs["program"].count(before) != 1:
        raise AssertionError(before)
    docs["program"] = docs["program"].replace(before, after)
    manifest["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
    return task.compile_task(None, manifest, documents=docs)


class ParallelWrites(TestCase):
    def test_same_proof_checks_three_or_four_targets_but_rejects_split(self):
        profile = family_graph.package(*PROFILE)[0]
        old = load(ROOT / "library/p7/ScalarWhile.json")
        self.assertEqual(profile["source"], old["source"])
        self.assertEqual(profile["proof"][:-1], old["proof"])
        rows = []
        for name in ("match", "doubling", "serial"):
            raw = source(name).read_text(encoding="utf8")
            report, digest = family_evidence.review(raw, None, PIN, *PROFILE)
            self.assertEqual(report["acceptance"], "open")
            self.assertEqual(report["task"]["proof"]["status"], "proved")
            self.assertEqual(report["task"]["execution"]["output"]["point"], {"x": 5, "y": 8})
            row, = report["revisions"]
            rows.append(row)
            self.assertEqual(row["runtime_refinement"], "open")
            if name == "serial":
                self.assertEqual(row["status"], "open")
                self.assertEqual(row["failed_declarations"], [THEOREM])
                self.assertFalse(any("family" in g for g in row["goals"].values()))
                continue
            self.assertEqual(row["status"], "proved")
            self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in row["axioms"].values()))
            deps = row["dependencies"][THEOREM]
            for op in ("whileLoop", "parallelUpdate", "prepareCons", "applyCons"):
                self.assertIn("ORProof.Auto." + op, deps)
            if name == "match":
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    family_evidence.review(source("serial").read_text(encoding="utf8"), None, PIN,
                                           *PROFILE, saved=report, expected=digest)
        self.assertEqual(len({g["optimality"]["statement"] for g in rows}), 1)
        self.assertEqual(len({g["optimality"]["obligation"] for g in rows}), 3)
        self.assertEqual(len({g["typed"] for g in rows}), 3)

    def test_all_feasible_pairs_and_actual_writes(self):
        programs = [task.compile_task(ROOT, load(source(k))) for k in ("match", "doubling")]
        for a, b in product(range(18), repeat=2):
            optimum = max(3*x+y for x, y in product(range(9), repeat=2) if x+y <= a and x <= b)
            for current in programs:
                row = execute(current, a, b)
                self.assertEqual(row["status"], "execution_checked", (a, b))
                point = row["output"]["point"]
                x, y = point["x"], point["y"]
                self.assertTrue(0 <= x <= 8 and 0 <= y <= 8 and x+y <= a and x <= b)
                self.assertEqual(3*x+y, optimum, (a, b, point))
        row = execute(programs[1], 13, 5)
        writes = [step["assignments"] for step in row["trace"] if step["op"] == "update"]
        self.assertEqual(writes[0], [["@3", None, 2], ["@2", None, 1], ["@0", None, 12], ["@1", None, 4]])
        self.assertEqual(len(writes), 3)
        self.assertEqual(row["counts"]["writes"], 4 + sum(map(len, writes)))

    def test_alias_and_sequential_read(self):
        with self.assertRaisesRegex(Diagnostic, "E_ALIAS"):
            replace_update(", kits = kits +", ", stock = kits +")
        serial = task.compile_task(ROOT, load(source("serial")))
        row = execute(serial, 1, 1)
        self.assertEqual(row["status"], "execution_error")
        self.assertEqual(row["diagnostic"]["code"], "E_INVARIANT")
        writes = [step["assignments"] for step in row["trace"] if step["op"] == "update"]
        self.assertEqual(writes, [[["@0", None, 0]], [["@1", None, 1], ["@2", None, 0]]])
