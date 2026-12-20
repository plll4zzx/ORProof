"""Kernel-checked bounded queue executions, including partial and empty exits."""
import json
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks.trace import ROOT
from core.math import Diagnostic, load
from core.program import run
from formal import kernel, queue_proof
from formal.revision import verifier
from frontends.task import compile_task, execute
from frontends.program_text import parse


def bounded(budget, base="pack-pause", *, machine=None, impossible=False, edits=()):
    m = load(ROOT / f"examples/tasks/{base}.json")
    m["editable"] = []
    m["imports"]["program"] = load(ROOT / "examples/tasks/pack-boxes.json")["imports"]["program"]
    with TemporaryDirectory() as tmp:
        for role, ref in m["imports"].items():
            data = (ROOT / ref["path"]).read_text(encoding="utf8")
            if role == "program":
                for old, new in edits:
                    assert old in data
                    data = data.replace(old, new)
            if role == "contract":
                data = json.dumps(
                    dict(
                        load(ROOT / ref["path"]),
                        steps=budget,
                        stop="bounded",
                        scope="instance",
                        guarantees=[{"kind": "optimal"}],
                    )
                )
            if role == "analysis" and machine is not None:
                model = json.loads(data)
                model["computation"]["limits"]["steps"] = machine
                data = json.dumps(model)
            if role == "problem" and impossible:
                model = json.loads(data)
                model["constraints"].append(["<", "capacity", 0])
                data = json.dumps(model)
            ref["sha256"] = kernel.digest(data)
            p = Path(tmp) / ref["path"]
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data.encode())
        return compile_task(Path(tmp), m)


def wide_box(*, infeasible=False):
    m = load(ROOT / "examples/tasks/net-flow.json")
    m["units"] = dict(parameters={"fee": "cost"}, decisions=dict(flow="count", buy="count"), objective="cost")
    with TemporaryDirectory() as tmp:
        for role, ref in m["imports"].items():
            text = (ROOT / ref["path"]).read_text(encoding="utf8")
            if role == "problem":
                model = json.loads(text)
                model["decisions"]["flow"]["domain"] = [-1000000, 1000000]
                model["decisions"]["buy"]["domain"] = [0, 15]
                model["assumptions"] = [["<", 0, "fee"]]
                model["constraints"] = [
                    ["or", ["==", "flow", 1], ["and", ["<", "buy", 7], ["<=", -4, "flow"]]],
                    ["<", "flow", -1000000 if infeasible else 20],
                ]
                product = ["*", "flow", ["-", "buy", 3]]
                capped = ["min", ["max", product, -200], 10]
                model["objective"] = ["*", "fee", ["+", capped, ["ceil_div", "buy", 3]]]
                text = json.dumps(model)
            if role == "contract":
                text = json.dumps(dict(json.loads(text), steps=100 if infeasible else 5))
            ref["sha256"] = kernel.digest(text)
            path = Path(tmp) / ref["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode())
        return compile_task(Path(tmp), m)


def observe(c):
    return run(c.revision.program, c.analysis, c.instance)


class QueueChecks(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        cls.manifest = load(ROOT / "examples/tasks/pack-pause.json")
        cls.current = compile_task(ROOT, cls.manifest)
        cls.execution = observe(cls.current)
        cls.report = execute(ROOT, cls.manifest, [], prove=True)

    def test_proven_coverage_and_independent_replay(self):
        proof = self.report["proof"]
        self.assertEqual(proof["scope"], "instance_search_exit")
        self.assertEqual(
            (proof["conclusion"], proof["optimality"], proof["family"]), ("feasible", "open", "open")
        )
        self.assertEqual(proof["bounds"], {"lower": 15, "upper": 27})
        self.assertEqual(proof["objective"], 15)
        q = proof["queue"]
        self.assertEqual(
            (q["limit"], q["steps"], q["left"], q["frontier"], q["remaining"]), (100, 95, 5, 3, 111)
        )
        self.assertTrue(
            {"checkedRun", "charged", "safe", "globalBound", "mapped", "checkedPause"} <= set(q["axioms"])
        )
        self.assertEqual(
            q["preservation"],
            dict(scope="all_successful_queue_runs_with_valid_annotations", transitions=12, initial_rank=243,
                 annotations=15, labels="lean_interval_model", totality="lean_policy"),
        )
        self.assertTrue(
            {"checkedLabels", "labelPrices", "leafWitnesses", "preservation", "progressCount",
             "annotationCount", "rootRank", "domainCheck"} <= set(q["axioms"])
        )
        self.assertEqual(q["family"], "open")
        self.assertEqual(q["policy"], dict(
            status="proved", scope="ordered_queue_policy", model="normalized_integer_box",
            selection="tail", split="first", reserve=10, minimum_steps=5, minimum_safe_reserve=9, step_bound=1949,
            sufficient_steps=1950, unique_exit=True, prefix_extension=True, host_refinement="open",
        ))
        self.assertTrue({"policyComplete", "policyMinimum", "policyRun", "policySteps", "policySufficient",
                         "policyMatches"} <= set(q["axioms"]))
        self.assertEqual(q["counts"], dict(split=7, exclude=3, visit=2, pending=3))
        self.assertEqual(proof["local"]["proved"], 21)
        self.assertEqual(
            execute(ROOT, self.manifest, [], saved=self.report, prove=True, cold=True), self.report
        )

    def test_structured_json_and_text_have_the_same_queue_theorem(self):
        manifest = deepcopy(self.manifest)
        text = (ROOT / manifest["imports"]["program"]["path"]).read_text(encoding="utf8")
        with TemporaryDirectory(dir=ROOT / ".tools" if (ROOT / ".tools").exists() else ROOT) as folder:
            path = Path(folder) / "queue.json"
            body = json.dumps(parse(text)[0])
            path.write_bytes(body.encode())
            manifest["imports"]["program"] = dict(
                path=path.relative_to(ROOT).as_posix(), sha256=kernel.digest(body)
            )
            saved = execute(ROOT, manifest, [], prove=True)
            rebuilt = execute(ROOT, manifest, [], saved=saved, prove=True, cold=True)
            self.assertEqual(saved, rebuilt)
            self.assertEqual(saved["proof"]["queue"]["module"], self.report["proof"]["queue"]["module"])
            self.assertNotEqual(saved["proof"]["task"], self.report["proof"]["task"])
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                execute(ROOT, manifest, [], saved=self.report, prove=True)

    def test_stop_before_first_visit_and_hard_interruption(self):
        c = bounded(5)
        early = queue_proof.certify(c, observe(c))
        self.assertEqual((early["incumbent"], early["conclusion"]), (None, "unknown"))
        self.assertEqual(early["bounds"], {"lower": None, "upper": 30})
        self.assertEqual((early["steps"], early["frontier"]), (5, 1))
        c = bounded(4)
        interrupted = observe(c)
        self.assertEqual(interrupted["diagnostic"]["code"], "E_RESOURCE")
        self.assertNotIn("output", interrupted)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            verifier()(c, interrupted)

    def test_effective_budget_is_the_minimum(self):
        c = bounded(500, machine=100)
        q = queue_proof.certify(c, observe(c))
        self.assertEqual((q["contract_steps"], q["machine_steps"], q["limit"]), (500, 100, 100))
        self.assertEqual(q["bounds"], self.report["proof"]["bounds"])
        self.assertNotEqual(q["subject"], self.report["proof"]["subject"])
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            queue_proof.generate(c, self.execution)

    def test_minimization_and_early_finish(self):
        c = bounded(25, "schedule")
        x = observe(c)
        q = queue_proof.certify(c, x)
        pending = x["output"]["certificate"]["frontier"]
        self.assertEqual([r["dual"] for r in pending], [1, 1, 2])
        self.assertEqual((q["bounds"], q["conclusion"]), ({"lower": 1, "upper": None}, "unknown"))
        c = bounded(500, "schedule")
        q = queue_proof.certify(c, observe(c))
        self.assertEqual((q["bounds"], q["conclusion"]), ({"lower": 2, "upper": 2}, "optimal"))
        self.assertTrue({"completed", "closedByRun", "preservation"} <= set(q["axioms"]))
        self.assertNotIn("checkedPause", q["axioms"])
        self.assertGreater(q["frontier"], 0)

    def test_breadth_first_signed_flow_with_rational_prices(self):
        m = load(ROOT / "examples/tasks/net-flow.json")
        report = execute(ROOT, m, [], prove=True, trace=True)
        q = report["proof"]["queue"]
        self.assertEqual(q["incumbent"], dict(flow=-1, buy=0))
        self.assertEqual(q["bounds"], dict(lower={"rat": [-1, 2]}, upper={"rat": [-1, 2]}))
        self.assertEqual((q["steps"], q["unit"], q["frontier"]), (81, 2, 11))
        self.assertEqual(q["counts"], dict(split=6, visit=2, exclude=1, prune=1, finish=11))
        self.assertEqual(q["preservation"]["initial_rank"], 24)
        self.assertEqual((q["policy"]["selection"], q["policy"]["split"]), ("head", "last"))
        self.assertEqual((q["policy"]["step_bound"], q["policy"]["sufficient_steps"]), (197, 198))
        self.assertEqual(q["preservation"]["annotations"], 21)
        self.assertTrue({"preservation", "closedByRun", "completed"} <= set(q["axioms"]))
        self.assertEqual(execute(ROOT, m, [], saved=report, prove=True, cold=True), report)

    def test_empty_problem_has_no_incumbent_or_bound(self):
        c = bounded(500, impossible=True)
        q = queue_proof.certify(c, observe(c))
        self.assertEqual((q["bounds"], q["conclusion"]), ({"lower": None, "upper": None}, "infeasible"))
        self.assertTrue({"noSolution", "closedEmpty", "emptyByRun", "preservation"} <= set(q["axioms"]))
        self.assertEqual((q["frontier"], q["incumbent"]), (0, None))

    def test_altered_host_evidence_and_source(self):
        for field in ("rank", "order", "bound", "point", "clock"):
            x = deepcopy(self.execution)
            cert = x["output"]["certificate"]
            if field == "rank":
                cert["remaining_rank"] -= 1
            elif field == "order":
                cert["frontier"].reverse()
            elif field == "bound":
                cert["bounds"]["upper"] = 14
            elif field == "point":
                cert["incumbent"]["x"][1] = 0
            else:
                x["counts"]["steps"] -= 1
            with self.subTest(field=field), self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                queue_proof.generate(self.current, x)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            queue_proof.certify(self.current, self.execution, "program v1")
        with patch.object(kernel, "check_module", return_value=("accepted", {}, "")):
            with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                queue_proof.certify(self.current, self.execution)

    def test_lean_rejects_bad_budget_cursor_queue_and_exit(self):
        code, names, _ = queue_proof.generate(self.current, self.execution)
        # Attack the generated propositions after all host checks, without
        # changing the emitted proof terms or allowing an incomplete audit.
        start = code.index("theorem checkedRun")
        header = code[:start]
        first = code[start : code.index("theorem charged")]
        for a, b in (
            ("limit : Nat := 100", "limit : Nat := 94"),
            ("(6, .focus 0)", "(6, .focus 1)"),
            ("(5, .pause)", "(5, .finish)"),
            ("⟨5, 95, [⟨[(0,0)", "⟨5, 95, [⟨[(1,1)"),
        ):
            self.assertIn(a, header)
            test = header.replace(a, b, 1) + first + "run_cmd ORProof.audit `checkedRun\n"
            status, _, log = kernel.check_module(
                kernel.ROOT, test, [n for n in names if n.startswith("regionCheck")] + ["checkedRun"]
            )
            self.assertNotEqual(status, "accepted", log)
            self.assertIn("error:", log)

    def test_forged_global_bound_is_not_a_proof(self):
        # Keep the replay and all three individual region prices intact.
        # Supply a normalized price of -14, i.e. an upper bound of 14 on a maximum of 15.
        code, names, _ = queue_proof.generate(self.current, self.execution)
        self.assertIn("def rootBound : Int := (-27)", code)
        broken = code.replace("def rootBound : Int := (-27)", "def rootBound : Int := (-14)")
        status, _, log = kernel.check_module(kernel.ROOT, broken, names)
        self.assertNotEqual(status, "accepted")
        self.assertIn(
            "sorryAx", next(line for line in log.splitlines() if line.startswith("ORPROOF_AXIOMS known "))
        )
        self.assertNotIn(
            "sorryAx", next(line for line in log.splitlines() if line.startswith("ORPROOF_AXIOMS checkedRun "))
        )

    def test_lean_rejects_omitted_promising_region(self):
        c = bounded(5)
        code, names, _ = queue_proof.generate(c, observe(c))
        a = code.index("def target : State")
        b = code.index("def limit")
        self.assertIn("(0,1)", code[a:b])
        broken = code[:a] + code[a:b].replace("(0,1)", "(0,0)", 1) + code[b:]
        status, _, log = kernel.check_module(kernel.ROOT, broken, names)
        self.assertNotEqual(status, "accepted")
        # The coverage obligation fails independently of the replay mismatch.
        self.assertIn("ORPROOF_FORBIDDEN sorryAx", log)
        self.assertIn(
            "sorryAx", next(line for line in log.splitlines() if line.startswith("ORPROOF_AXIOMS coverAll "))
        )

    def test_minimum_proved_reserve_improves_the_incumbent_under_equal_budget(self):
        base = load(ROOT / "examples/tasks/pack-95.json")
        tight = load(ROOT / "examples/tasks/pack-95-tight.json")
        original = compile_task(ROOT, base)
        proof = execute(ROOT, base, [], prove=True, trace=True)["proof"]
        plan = proof["queue"]["policy"]
        self.assertEqual(plan["status"], "proved")
        self.assertIn("policyThreshold", proof["queue"]["axioms"])
        old = (ROOT / base["imports"]["program"]["path"]).read_text(encoding="utf8")
        new = (ROOT / tight["imports"]["program"]["path"]).read_text(encoding="utf8")
        self.assertEqual(new, old.replace(f'q_left < {plan["reserve"]}', f'q_left < {plan["minimum_safe_reserve"]}'))
        base["imports"]["program"] = tight["imports"]["program"]
        self.assertEqual(base, tight)
        candidate = compile_task(ROOT, tight)
        self.assertEqual(original.analysis.contract.id, candidate.analysis.contract.id)
        self.assertEqual(original.instance.id, candidate.instance.id)
        updated = execute(ROOT, tight, [], prove=True, trace=True)["proof"]
        self.assertNotEqual(proof["subject"], updated["subject"])
        for p, reserve, used, feasible in ((proof, 10, 87, 12), (updated, 9, 95, 15)):
            q = p["queue"]
            self.assertEqual((q["limit"], q["steps"], q["policy"]["reserve"]), (95, used, reserve))
            self.assertEqual(q["bounds"], dict(lower=feasible, upper=27))
            self.assertEqual((p["optimality"], p["conclusion"]), ("open", "feasible"))
            self.assertTrue({"policyComplete", "policyRun", "checkedPause"} <= set(q["axioms"]))

    def test_nine_step_reserve_is_safe_and_eight_can_strand_the_queue(self):
        # At budget 12 the third test leaves exactly 8 steps. Spending them
        # on a branch can strand the next loop just before its pause.
        weak = (("q_left < 10", "q_left < 8"),)
        failed = observe(bounded(12, edits=weak))
        self.assertEqual(failed["diagnostic"]["code"], "E_RESOURCE")
        self.assertNotIn("output", failed)
        early = bounded(5, edits=weak)
        q = queue_proof.certify(early, observe(early))
        self.assertEqual((q["exit"], q["policy"]["status"]), ("partial", "refuted"))
        self.assertEqual((q["policy"]["minimum_safe_reserve"], q["policy"]["counterexample_steps"]), (9, 12))
        self.assertTrue({"checkedPause", "policyThreshold", "policyStranded", "policyRefuted"} <= set(q["axioms"]))
        self.assertNotIn("policyComplete", q["axioms"])
        for budget, expected in ((12, 5), (13, 13)):
            c = bounded(budget, edits=(("q_left < 10", "q_left < 9"),))
            q = queue_proof.certify(c, observe(c))
            self.assertEqual(q["steps"], expected)
            self.assertEqual((q["policy"]["reserve"], q["policy"]["step_bound"]), (9, 1949))
            self.assertEqual(q["policy"]["sufficient_steps"], 1949)
            self.assertIn("policyRun", q["axioms"])

    def test_mixed_axis_policy_and_unmatched_control_flow(self):
        # The theorem covers the cross product of both orders, without
        # recognizing a task or the file the program came from.
        for edit, order, axis in (
            (("q_first", "q_last"), "tail", "last"),
            (("q - 1", "0"), "head", "first"),
        ):
            c = bounded(35, edits=(edit,))
            q = queue_proof.certify(c, observe(c))
            self.assertEqual((q["policy"]["selection"], q["policy"]["split"]), (order, axis))
            self.assertIn("policyComplete", q["axioms"])
        other = bounded(5, edits=(("q - 1", "q - q"),))
        q = queue_proof.certify(other, observe(other))
        self.assertEqual((q["exit"], q["policy"]["status"]), ("partial", "open"))
        self.assertIn("checkedPause", q["axioms"])
        self.assertNotIn("policyMatches", q["axioms"])

    def test_unvisited_branch_change_invalidates_only_the_policy_certificate(self):
        c = bounded(5)
        src, names, _ = queue_proof.generate(c, observe(c))
        self.assertEqual(src.count(".prune 1,"), 1)
        altered = src.replace(".prune 1,", ".prune 0,")
        status, axs, log = kernel.check_module(kernel.ROOT, altered, names)
        self.assertNotEqual(status, "accepted", log)
        for theorem in ("policyMatches", "policyComplete", "policyMinimum", "policyRun"):
            self.assertIn("sorryAx", axs[theorem], log)
        for theorem in ("checkedRun", "checkedPause", "exactLabels"):
            self.assertNotIn("sorryAx", axs[theorem], log)

    def test_large_instance_has_no_cartesian_proof_obligations(self):
        manifest = load(ROOT / "examples/tasks/pack-interval.json")
        with patch("formal.box_trace.generate", side_effect=AssertionError("finite comparison path")), \
                patch("core.contracts.check.decision_domain", side_effect=AssertionError("point enumeration")):
            report = execute(ROOT, manifest, [], prove=True, trace=True)
        proof = report["proof"]
        q = proof["queue"]
        self.assertEqual((q["domain_size"], q["checked_points"], q["enumeration_control"]), (2**20, 0, False))
        self.assertEqual(q["counts"], dict(split=20, exclude=1, visit=1, finish=19))
        self.assertEqual((q["steps"], q["preservation"]["annotations"]), (178, 41))
        self.assertIn("policyRun", q["axioms"])
        self.assertEqual(q["bounds"], dict(lower=209, upper=209))
        self.assertEqual(q["incumbent"]["x"], [1] * 19 + [0])
        self.assertEqual((proof["optimality"], proof["family"]), ("proved", "open"))
        self.assertTrue({"closedByRun", "completed", "exactLabels", "checkedLabels"} <= set(q["axioms"]))
        self.assertFalse({"coverAll", "prices", "remaining", "noSolution"} & set(q["axioms"]))
        self.assertFalse(any(n.startswith("regionCheck") for n in q["axioms"]))
        for checks in q["annotation_checks"].values():
            self.assertTrue(set(checks) <= set(q["axioms"]))

    def test_nonlinear_signed_interval_pause_and_empty_exits(self):
        for empty in (False, True):
            with self.subTest(empty=empty):
                c = wide_box(infeasible=empty)
                q = queue_proof.certify(c, observe(c))
                self.assertEqual((q["unit"], q["checked_points"], q["domain_size"]), (2, 0, 32000016))
                self.assertEqual(q["conclusion"], "infeasible" if empty else "unknown")
                self.assertIn("emptyByRun" if empty else "checkedPause", q["axioms"])
                self.assertNotIn("noSolution", q["axioms"])
                self.assertEqual(q["bounds"]["lower"], None if empty else {"rat": [-100, 1]})

    def test_arithmetic_tree_cannot_drift_from_the_point_semantics(self):
        # The host execution, all region labels, and both point functions remain unchanged.
        src, names, _ = queue_proof.generate(self.current, self.execution)
        a = src.index("def intervalModel")
        b = src.index("theorem costAgrees")
        for old, new, theorem in (
            ("(.const (3))", "(.const (4))", "costAgrees"),
            ("(.le ", "(.lt ", "constraintsAgree"),
        ):
            with self.subTest(theorem=theorem):
                self.assertIn(old, src[a:b])
                altered = src[:a] + src[a:b].replace(old, new, 1) + src[b:]
                status, axs, log = kernel.check_module(kernel.ROOT, altered, names)
                self.assertNotEqual(status, "accepted", log)
                self.assertIn("sorryAx", axs[theorem], log)
                self.assertIn("sorryAx", axs["preservation"], log)
                self.assertNotIn("sorryAx", axs["checkedRun"], log)
                self.assertNotIn("sorryAx", axs["coverAll"], log)

    def test_a_conservative_but_different_intermediate_price_is_detected(self):
        src, names, _ = queue_proof.generate(self.current, self.execution)
        old = "-30, false⟩] 2 162"
        self.assertEqual(src.count(old), 1)
        altered = src.replace(old, "-31, false⟩] 2 162")
        status, axs, log = kernel.check_module(kernel.ROOT, altered, names)
        self.assertNotEqual(status, "accepted", log)
        self.assertIn("sorryAx", axs["exactLabels"], log)
        for name in ("checkedRun", "preservation", "labelPrices", "globalBound", "checkedPause"):
            self.assertNotIn("sorryAx", axs[name], log)

    def test_invalid_intermediate_price_rejected_despite_valid_final_bounds(self):
        # A short-lived internal node has upper bound 14 despite containing a
        # value-15 point. It is split before a solution is found, so neither
        # the branch decisions nor the final queue change.
        self.check_label_failure("-30, false⟩] 2 162", "-14, false⟩] 2 162", "labelPrices", "leafWitnesses")

    def test_optimistic_leaf_price_needs_a_real_witness(self):
        # An upper bound of 13 is legal on a leaf worth 12 but cannot be
        # used as an incumbent. A later visit still gives the same optimum.
        self.check_label_failure("-12, false⟩", "-13, false⟩", "leafWitnesses", "labelPrices")

    def check_label_failure(self, old, new, failed, unaffected):
        code, names, _ = queue_proof.generate(self.current, self.execution)
        self.assertEqual(code.count(old), 1)
        status, axs, log = kernel.check_module(kernel.ROOT, code.replace(old, new), names)
        self.assertNotEqual(status, "accepted", log)
        for name in (failed, "checkedLabels", "preservation", "globalBound", "checkedPause"):
            self.assertIn("sorryAx", axs[name], log)
        for name in ("checkedRun", "charged", "coverAll", "prices", "witnessed", "reportedBound", unaffected):
            self.assertNotIn("sorryAx", axs[name], log)
