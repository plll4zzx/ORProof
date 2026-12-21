"""Rebuild the domain inventory from source in Lean, outside the Python guard walker."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from checks import vector_order as review
from tests.test_revision import ROOT, example


def subject():
    manifest = example("schedule")
    problem = review.load(ROOT/manifest["imports"]["problem"]["path"])
    first, second = ["at", "m", 0], ["at", "m", 1]
    problem["assumptions"] = [["or", True, ["==", ["ceil_div", 1, 0], 0]]]
    problem["constraints"] = [
        ["or", ["==", first, 0], ["and", ["==", second, 1], ["==", ["ceil_div", 1, second], 1]]]]
    # The inner extent and fallback refer to the outer i. Both feasible and
    # infeasible points must contribute, without sharing or deduplicating sites.
    problem["objective"] = ["sum", "i", "n", ["maximum", "i", "i", ["at", "p", "i"], ["at", "p", "i"]]]
    with TemporaryDirectory(dir=ROOT/".tools" if (ROOT/".tools").exists() else ROOT) as tmp:
        text = json.dumps(problem)
        path = Path(tmp)/"problem.json"
        path.write_bytes(text.encode())
        manifest["imports"]["problem"] = dict(path=path.relative_to(ROOT).as_posix(), sha256=review.kernel.digest(text))
        current = review.compile_task(ROOT, manifest)
        raw = " ".join(json.dumps(review.source(ROOT, k, manifest["imports"][k]), ensure_ascii=False)
                       for k in ("problem", "instance", "contract"))
    return raw, review.audit_domains(current)


class Reachability(TestCase):
    @classmethod
    def setUpClass(cls):
        review.kernel.lake(review.kernel.ROOT, "build", "ORProof.Reachability").check_returncode()
        cls.raw, cls.report = subject()

    def check_sites(self, report):
        module = f"""import ORProof.Reachability
import ORProof.Audit
open ORProof.VectorTask
def model : Model := readVectorModel {self.raw}
theorem inventory : domainSites model = some {review.literal_sites(report)} := by decide +kernel
run_cmd ORProof.audit `inventory
"""
        return review.kernel.audited_module(review.kernel.ROOT, module, ["inventory"])

    def test_nested_shadowing_unreachable_divisor_and_infeasible_points(self):
        rows = [r for r in self.report["goals"] if r["module"] == "problem"]
        self.assertEqual([r["reached"] for r in rows], [0, 8, 4, 2, 2, 8, 24, 24, 8])
        status, audit, log = self.check_sites(self.report)
        self.assertEqual(status, "accepted", log[:900])
        self.assertIn("inventory", audit)

    def test_omitted_unreached_site_wrong_context_path_rule_or_count(self):
        for change in ("omit", "guard", "path", "rule", "count"):
            report = deepcopy(self.report)
            rows = report["goals"]
            if change == "omit":
                del rows[0]
            elif change == "guard":
                rows[-1]["context"][-1]["when"] = "each"
            elif change == "path":
                rows[-1]["path"] = rows[-2]["path"]
            elif change == "rule":
                rows[-3]["empty"] = "zero"
            else:
                rows[-1]["reached"] -= 1
            with self.subTest(change=change):
                status, _, log = self.check_sites(report)
                self.assertNotEqual(status, "accepted")
                self.assertIn("error:", log)
                self.assertIn("decide", log)
