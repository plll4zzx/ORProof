"""Public regressions for replacing a procedure and restricting a live action set."""
from itertools import product
import json
from unittest import TestCase

from core.math import load
from core.program import run
from formal import kernel
from formal.local_proofs import LocalSession, environment
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

EXAMPLES = ROOT/"examples/p7"
LOCATION = EXAMPLES/"location"
CENTER = "3c09837aa8a66ef8dffc2ddfa688622e1eb0aca8f1bc1048ba831fa0b4d45074"
COVER = "6528e26fad4ea47c992fa799300146b6e04d6d5e70af68fbdf505bdb8f4d7128"


def read(path):
    return path.read_text(encoding="utf8")


class ReuseExamples(TestCase):
    def test_algorithm_replacement_and_truncation(self):
        result, _ = family_evidence.review(read(LOCATION/"seek-task.json"), read(LOCATION/"seek-changes.json"),
                                           PIN, "CenterAuto.json", CENTER, shared=1)
        self.assertEqual(result["cold"], "identical_single_file")
        self.assertEqual(result["acceptance"], "open")
        graphs = result["revisions"]
        self.assertEqual([g["status"] for g in graphs], ["proved","proved","open"])
        self.assertEqual([g["execution_counts"]["steps"] for g in graphs], [13,8,7])
        self.assertEqual([len(g["goals"]) for g in graphs], [29,33,29])
        self.assertEqual(len({g["optimality"]["obligation"] for g in graphs}), 3)
        self.assertEqual(len({g["optimality"]["statement"] for g in graphs}), 1)
        root = "ORProof.Auto.sourceOptimal"
        self.assertEqual(graphs[-1]["failed_declarations"], [root])
        self.assertIn("sorryAx", graphs[-1]["diagnostic_audit"][root])
        self.assertTrue(all(h["same_instance_claim"] for h in result["task"]["history"]))
        self.assertEqual(result["task"]["proof"]["status"], "proved")
        first, second, third = result["reuse"]
        self.assertFalse(first["declarations"]["reused"])
        self.assertEqual(second["declarations"], third["declarations"])
        for row in (second,third):
            self.assertEqual(row["modules"][0], first["modules"][0])
            self.assertIn(root, row["declarations"]["rechecked"])
            self.assertLess(row["bytes_checked"], row["cold_bytes"])
        active = second["theorems"][root]
        self.assertEqual(set(active["reused"]), set(graphs[1]["dependencies"][root]))
        self.assertEqual(len(active["reused"]), 3)
        self.assertEqual({graphs[1]["goals"][k]["kind"] for k in active["goals"]},
                         {"termination","exit_coverage","feasibility","quality"})
        self.assertFalse(third["theorems"][root]["linked"])
        self.assertEqual(third["theorems"][root]["removed"], active["reused"])

    def test_compare_with_all_sites_including_negative_coordinates_and_ties(self):
        current = task.compile_task(ROOT, load(LOCATION/"seek-task.json"))
        chain = [current]
        for change in load(LOCATION/"seek-changes.json"):
            chain.append(chain[-1].revise(change))
        for i, current in enumerate(chain):
            failures = 0
            for a,b in product(range(-4,12), repeat=2):
                instance = current.instance.problem.bind(dict(a=a,b=b))
                result = run(current.revision.program, current.analysis, instance)
                x = result["output"]["point"]["x"]
                costs = [max(abs(x-a),abs(x-b)) for x in range(8)]
                self.assertIn(x, range(8))
                self.assertEqual(costs[x], result["exit"]["objective"])
                self.assertEqual(result["status"],
                                 "execution_checked" if costs[x] == min(costs) else "counterexample")
                failures += costs[x] > min(costs)
                if a == b == 7:
                    self.assertEqual(x, 6 if i == 2 else 7)
            self.assertEqual(failures, 124 if i == 2 else 0)

    def test_lost_action_with_same_answer_cannot_keep_any_family_link(self):
        example = EXAMPLES/"cover"
        result, _ = family_evidence.review(read(example/"task.json"), read(example/"remove.json"),
                                           PIN, "CoverFamily.json", COVER, shared=11)
        first, last = result["revisions"]
        self.assertEqual([first["status"],last["status"]], ["proved","open"])
        self.assertEqual(result["task"]["proof"]["status"], "proved")
        self.assertTrue(result["task"]["history"][0]["same_instance_claim"])
        self.assertFalse(first["goals"].keys() & last["goals"].keys())
        self.assertFalse(any("family" in g for g in last["goals"].values()))
        delta = result["reuse"][1]
        self.assertEqual(len(delta["declarations"]["reused"]), 87)
        self.assertEqual(len(delta["declarations"]["rechecked"]), 5)
        self.assertTrue(set(last["failed_declarations"]) <= set(delta["declarations"]["rechecked"]))
        self.assertEqual(set(delta["theorems"][first["theorem"]]["removed"]),
                         set(first["dependencies"][first["theorem"]]))
        self.assertEqual(len(delta["local"]["reused"]), 3)
        self.assertEqual(len(delta["local"]["rechecked"]), 7)
        failed = [g["kind"] for g in last["goals"].values() if any(
            leaf["status"] == "open" for leaf in g["local"])]
        self.assertEqual(failed, ["progress_or_fallback"])

    def test_repricing_reuses_universal_successors_and_checks_new_score_reads(self):
        example = EXAMPLES/"cover"
        result, _ = family_evidence.review(read(example/"task.json"), read(example/"reprice.json"),
                                           PIN, "CoverFamily.json", COVER, shared=11)
        self.assertEqual(result["cold"], "identical_single_file")
        self.assertEqual([r["status"] for r in result["revisions"]], ["proved"]*4)
        work = [r["local"] for r in result["reuse"]]
        self.assertEqual([len(w["reused"]) for w in work], [0,9,9,9])
        self.assertEqual([len(w["rechecked"]) for w in work], [10,1,1,2])
        for r,w in zip(result["revisions"],work,strict=True):
            leaves = {leaf["site"]:leaf for g in r["goals"].values() for leaf in g["local"]}
            self.assertTrue(all(leaf["status"] == "proved" for leaf in leaves.values()))
            self.assertEqual(set(leaves), set(w["reused"]+w["rechecked"]))
            self.assertTrue(all(m["status"] == "accepted" for m in w["modules"]))
        self.assertEqual({s.split("#")[1].split("@")[0] for s in work[-1]["rechecked"]},
                         {"selector_membership","score_domain"})

    def test_array_bound_and_disjointness_must_be_proved(self):
        env = environment(kernel.build(kernel.ROOT))
        example = EXAMPLES/"cover"
        for target, failure in (("selected[right[edge]] = 2","preserve"),
                                ("selected[left[edge] + 0] = 1","disjoint_writes")):
            manifest = load(example/"task.json")
            _, docs = family_evidence.snapshot(manifest, [])
            docs["program"] = docs["program"].replace("selected[right[edge]] = 1",target)
            manifest["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
            current = task.compile_task(None,manifest,documents=docs)
            report = LocalSession(cold=True).check(current,env)
            self.assertIn(failure, [g["kind"] for g in report["goals"] if g["status"] == "open"])

    def test_fixed_selector_remains_a_dependency_of_every_chosen_path(self):
        example = EXAMPLES/"cover"
        manifest = load(example/"task.json")
        _, docs = family_evidence.snapshot(manifest, [])
        docs["contract"] = json.dumps(dict(json.loads(docs["contract"]), actions="fixed"))
        manifest["imports"]["contract"]["sha256"] = kernel.digest(docs["contract"])
        base = task.compile_task(None,manifest,documents=docs)
        price = load(example/"reprice.json")[0]
        changed = base.revise(dict(price, task=base.task_ref, base=base.id))
        env = environment(kernel.build(kernel.ROOT))
        session = LocalSession()
        def goals(c):
            return {g["kind"]:g for g in session.check(c,env)["goals"]}
        left, right = goals(base), goals(changed)
        self.assertEqual(left["progress_or_fallback"]["key"],right["progress_or_fallback"]["key"])
        for kind in ("selector_membership","definedness","disjoint_writes","preserve","rank_decrease"):
            self.assertNotEqual(left[kind]["key"],right[kind]["key"])
            self.assertIn("ORProof.LocalRange.First",right[kind]["proposition"])
