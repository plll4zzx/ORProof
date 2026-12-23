"""Exercise the existing family checker with consecutive scalar loops."""
from itertools import product
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import family_graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

EX = ROOT/"examples/p7/sequence"
QUEUE = ("QueueStages.json", "b291569dd9e59fde5f557d748ca2bc7f943e78f3e778acf7d3db126f7a172726")
CUT = ("CutStages.json", "a53cfda10912e22aa32a4049e973369745adf83e2b8d4af49138e95fc408e267")
THEOREM = "ORProof.Auto.sourceOptimal"


def source(name):
    return EX/(name+"-task.json")


def execute(current, a, b):
    return run(current.revision.program, current.analysis, current.instance.problem.bind(dict(a=a, b=b)))


class Sequence(TestCase):
    def test_same_entry_across_objectives_and_control_flow(self):
        left, right = (family_graph.package(*profile)[0] for profile in (QUEUE, CUT))
        for field in ("source", "proof", "declarations"):
            self.assertEqual(left[field], right[field])
        self.assertNotEqual(left["context"]["direction"], right["context"]["direction"])
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            family_graph.context(left, task.compile_task(ROOT, load(source("cut"))).index())
        graphs = {}
        for name in ("queues", "weak", "repair", "short", "batch", "cut"):
            with self.subTest(program=name):
                raw = source(name).read_text(encoding="utf8")
                profile = CUT if name == "cut" else QUEUE
                report, digest = family_evidence.review(raw, None, PIN, *profile)
                self.assertEqual(report["task"]["proof"]["status"], "proved")
                graph, = report["revisions"]
                graphs[name] = graph
                self.assertEqual(graph["runtime_refinement"], "open")
                pending = {(g["path"], g["kind"]) for g in report["task"]["proof"]["local"]["goals"]
                           if g["status"] != "proved"}
                if name == "weak":
                    weak_report, weak_digest = report, digest
                    origins = report["task"]["compiled"]["origin_map"]
                    missing = [g for g in report["task"]["proof"]["local"]["goals"] if g["status"] == "open"]
                    self.assertEqual({origins[g["obligation"]]["line"] for g in missing}, {5, 7})
                    self.assertTrue(all(g["proposition"] and g["uses"] for g in missing))
                    self.assertEqual(pending, {("/body/1", "rank_nonnegative"), ("/body/2", "init")})

                if name in ("short", "repair"):
                    self.assertFalse(pending)
                if name in ("weak", "short"):
                    self.assertEqual(graph["status"], "open")
                    self.assertEqual(graph["failed_declarations"], [THEOREM])
                    self.assertNotIn("dependencies", graph)
                    continue
                self.assertEqual(graph["status"], "proved")
                self.assertIn("ORProof.Auto.whileLoop", graph["dependencies"][THEOREM])
                self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in graph["axioms"].values()))
                if name == "batch":
                    self.assertIn("ORProof.Segment.branch", graph["dependencies"][THEOREM])
                if name == "repair":
                    with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                        family_evidence.review(raw, None, PIN, *profile, saved=weak_report, expected=weak_digest)
        self.assertEqual(len({g["optimality"]["statement"] for g in graphs.values()}), 2)
        self.assertEqual(len({g["optimality"]["obligation"] for g in graphs.values()}), 6)

    def test_boundary_inputs_and_early_stop(self):
        programs = {k:task.compile_task(ROOT, load(source(k))) for k in ("queues","weak","repair","batch","cut","short")}
        for a, b in product(range(18), repeat=2):
            minimum = min(2*s + 5*max(0,a+b-s) for s in range(13))
            for name in ("queues","weak","repair","batch"):
                run_row = execute(programs[name], a, b)
                self.assertEqual(run_row["status"], "execution_checked", (name,a,b))
                staff = run_row["output"]["point"]["staff"]
                self.assertTrue(0 <= staff <= 12)
                self.assertEqual(2*staff + 5*max(0,a+b-staff), minimum)
            best = max(5*x + 2*y for x, y in product(range(9), repeat=2) if 2*x+y <= a and x <= b)
            row = execute(programs["cut"], a, b)
            self.assertEqual(row["status"], "execution_checked", (a,b))
            point = row["output"]["point"]
            x, y = point["x"], point["y"]
            self.assertTrue(0 <= x <= min(8,b) and 0 <= y <= 8 and 2*x+y <= a)
            self.assertEqual(5*x + 2*y, best)
        self.assertEqual(execute(programs["short"], 13, 5)["status"], "execution_checked")
        self.assertEqual(execute(programs["short"], 0, 1)["status"], "counterexample")

    def test_repair_changes_only_the_missing_assertion(self):
        weak, fixed = [(EX/(name+".orp")).read_text(encoding="utf8") for name in ("weak", "repair")]
        self.assertEqual(weak.replace(" decreases 12 - hired",
                                      " invariant hired <= min(12, a + b) decreases 12 - hired", 1), fixed)
        before, after = [load(source(name)) for name in ("weak", "repair")]
        for manifest in (before, after):
            del manifest["imports"]["program"]
        self.assertEqual(before, after)

    def test_second_loop_final_decrease_is_checked(self):
        manifest = load(source("queues"))
        docs = {key:task.source(ROOT, key, ref) for key, ref in manifest["imports"].items()}
        before, sep, after = docs["program"].rpartition("decreases 12 - hired")
        self.assertTrue(sep)
        docs["program"] = before + "decreases max(1, 12 - hired)" + after
        manifest["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
        current = task.compile_task(None, manifest, documents=docs)
        sample = execute(current, 13, 5)
        self.assertEqual(sample["status"], "execution_checked")
        failed = execute(current, 11, 1)
        self.assertEqual(failed["status"], "execution_error")
        self.assertEqual(failed["diagnostic"]["code"], "E_RANK")
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", *family_graph.MODULES).check_returncode()
        bundle = family_graph.package(*QUEUE)
        code = family_graph.generate(bundle, current, sample)
        status, audit, _ = kernel.audited_module(kernel.ROOT, code, bundle[0]["declarations"])
        self.assertNotEqual(status, "accepted")
        self.assertIn("sorryAx", audit[THEOREM])
        self.assertEqual(audit["ORProof.Auto.checked"], [])
        self.assertEqual(audit["ORProof.Auto.translation"], [])
