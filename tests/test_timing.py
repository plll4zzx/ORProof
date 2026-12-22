"""Independent source enumeration, submitted policies and counterfactual proof replay."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from core.analysis.timing import compare, validate
from core.math import Diagnostic, identity, load
from formal import kernel, timing
from frontends import task, timing as cli
from library.allocation.projection import project

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"


def variant(*capacities):
    manifest = load(EX / "tasks/periods-ab.json")
    docs = {role: task.source(ROOT, role, ref) for role, ref in manifest["imports"].items()}
    transform = manifest["transforms"][0]
    transform["scenarios"] = [dict(name="case"+str(i), capacity=cap) for i, cap in enumerate(capacities)]
    problem, *_ = project(json.loads(docs["instance"]), transform)
    docs["problem"] = json.dumps(problem)
    manifest["imports"]["problem"]["sha256"] = kernel.digest(docs["problem"])
    return task.compile_task(None, manifest, documents=docs).projection


def enumerate_source(spec, caps):
    # Enumerate even schedules that purchase extra capacity, independently of the projection.
    rows = [[r for r in product(range(q+1), repeat=len(spec["buckets"])) if sum(r) == q]
            for q in spec["demand"]]
    totals = 0
    answers = set()
    for matrix in product(*rows):
        totals += 1
        if any(sum(column) > limit for column, limit in zip(zip(*matrix), caps + [0, 0])):
            continue
        if any(x < spec["locked"][i][j] or x and spec["shifts"][j] > spec["deadlines"][i]
               for i, row in enumerate(matrix) for j, x in enumerate(row)):
            continue
        answers.add(matrix)
    return totals, answers


class TimingTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ab, cls.bc = [task.compile_task(ROOT, load(EX / f"tasks/periods-{n}.json")).projection
                          for n in ("ab", "bc")]
        cls.raw = (EX / "tasks/periods-ab.json").read_text()
        cls.policy = load(EX / "production/periods-ab-policy.json")

    def test_all_original_matrices_and_earliest(self):
        for b, first, count in [(self.ab, 1, 0), (self.bc, 0, 1),
                                (variant([3, 3], [3, 4]), 0, 2), (variant([1, 4], [3, 4]), None, 0)]:
            report = compare(b)
            self.assertEqual((report["earliest"], report["common"]), (first, count))
            cases = json.loads(b.manifest_text)["transforms"][0]["scenarios"]
            feasible = {}
            for case in cases:
                total, feasible[case["name"]] = enumerate_source(json.loads(b.allocation_text), case["capacity"])
                self.assertEqual(total, 1000)
            for k, profile in enumerate(report["profiles"]):
                self.assertEqual(profile["stage"], k)
                self.assertEqual(profile["feasible"], first is not None and k >= first)
                expected = []
                for case in cases:
                    key = case["capacity"][:k]
                    choices = set.intersection(*(feasible[c["name"]] for c in cases if c["capacity"][:k] == key))
                    first_matrix = list(map(list, min(choices))) if choices else None
                    expected.append(dict(scenario=case["name"], visible=key, count=len(choices), witness=first_matrix))
                self.assertEqual(profile["observations"], expected)

    def test_policies_bind_names_original_constraints_and_whole_matrices(self):
        p = deepcopy(self.policy)
        validate(self.ab, p)
        self.assertNotEqual(p["allocations"][0][1], compare(self.ab)["profiles"][2]["observations"][0]["witness"])
        validate(self.ab, dict(p, stage=1))
        validate(self.bc, load(EX / "production/periods-bc-policy.json"))
        rows = p["allocations"]
        for change, code in [
            (dict(stage=0), "E_FUTURE"), (dict(stage=True), "E_RANGE"), (dict(stage=3), "E_RANGE"),
            (dict(allocations=rows[:1]), "E_COVERAGE"), (dict(allocations=rows[::-1]), "E_COVERAGE"),
            (dict(binding=self.bc.id), "E_SCOPE"), (dict(schema="other"), "E_SCOPE")]:
            with self.subTest(change=change), self.assertRaisesRegex(Diagnostic, code):
                validate(self.ab, dict(p, **change))
        for row, code in [([True, 1, 0, 0], "E_SHAPE"), ([2], "E_SHAPE"), ([1, 0, 1, 0], "E_RECOVERY"),
                          ([1, 1, 0, 0], "E_RECOVERY")]:
            changed = deepcopy(p)
            changed["allocations"][0][1][0] = row
            with self.assertRaisesRegex(Diagnostic, code):
                validate(self.ab, changed)

    def test_labels_are_not_observations(self):
        for cap, stage in [([3, 4], 1), ([3, 3], 2)]:
            b = variant([3, 3], cap)
            p = dict(deepcopy(self.policy), binding=b.id, stage=stage)
            for i, row in enumerate(p["allocations"]):
                row[0] = "case"+str(i)
            if stage == 1:
                validate(b, dict(p, stage=2))
            else:
                p["allocations"][1][1] = compare(b)["profiles"][2]["observations"][1]["witness"]
            with self.assertRaisesRegex(Diagnostic, "E_FUTURE"):
                validate(b, p)

    def test_kernel_checks_original_counts_separation_and_submission(self):
        for b, name, theorem in [(self.ab, "ab", "strictGap"), (self.bc, "bc", "uniqueSchedule"),
                                 (variant([1, 4], [3, 4]), None, "firstStage")]:
            policy = (EX / f"production/periods-{name}-policy.json").read_text() if name else None
            proof = timing.certify(b, compare(b), policy)
            for decl in (theorem, "profilesExact", "possibleExactly", "actualBefore", "fullRevelation"):
                self.assertIn("host_"+decl, proof["axioms"])
            self.assertEqual("host_policyBound" in proof["axioms"], name is not None)

    def test_kernel_rejects_unchecked_host_results_and_changed_claim(self):
        b = self.ab
        summary = compare(b)
        submitted = json.dumps(self.policy)
        kernel.build(kernel.ROOT)
        self.assertEqual(kernel.lake(kernel.ROOT, "build", "ORProof.Timing", "ORProof.Expected").returncode, 0)

        def reject(report=summary, policy=submitted, weaken=False):
            checks = timing.obligations(b, report, policy)
            code, names = timing.generate(b, report, policy)
            if weaken:
                start, end = code.index("theorem firstStage"), code.index("theorem strictGap")
                code = code[:start]+"theorem firstStage : True := trivial\n"+code[end:]
            code, names = checks.attach(code, names)
            status, _, log = kernel.audited_module(kernel.ROOT, code, names)
            self.assertNotEqual(status, "accepted")
            self.assertIn("ORPROOF_STATEMENT" if weaken else "error:", log, log[-400:])

        reject(dict(summary, common=2))
        reject(dict(summary, earliest=2))
        for field, fake in [("count", 1), ("visible", [2]), ("witness", self.policy["allocations"][0][1])]:
            report = deepcopy(summary)
            report["profiles"][1]["observations"][0][field] = fake
            reject(report)
        reject(policy=json.dumps(dict(self.policy, stage=0)))
        reject(policy=json.dumps(dict(self.policy, binding=self.bc.id)))
        reject(weaken=True)

    def test_report_keeps_actual_exit_separate_from_later_policy(self):
        from tests.p7.unweighted import PIN
        submitted = json.dumps(self.policy)
        report, pin = cli.review(self.raw, submitted, PIN)
        self.assertEqual(cli.summarize(report), dict(actual="no_common_decision", common=0,
                                                     earliest=1, feasible=[False, True, True], candidate_stage=2))
        self.assertEqual((report["actual_stage"], report["publication"], report["acceptance"]),
                         (0, "withheld", "open"))
        self.assertIsNone(report["run"]["proof"]["original"]["decision"])
        self.assertEqual(pin, identity(cli.SCHEMA, report))
        report["actual_stage"] = 2
        with self.assertRaisesRegex(Diagnostic, "identical reconstruction"):
            cli.review(self.raw, submitted, PIN, saved=report, expected=identity(cli.SCHEMA, report))

    def test_replay_matches_all_source_bytes_before_execution(self):
        refs = json.loads(self.raw)["imports"]
        submitted = json.dumps(self.policy)
        inputs = dict(cli.scope_proof.binding(self.raw, submitted, "base"), imports={
            k: kernel.digest(task.source(ROOT, k, ref, original=True)) for k, ref in refs.items()})
        saved = dict(schema=cli.SCHEMA, binding=inputs)
        pin = identity(cli.SCHEMA, saved)
        with patch.object(task, "execute", side_effect=AssertionError("must not run")):
            for raw, proposal, baseline, expected in [(self.raw+" ", submitted, "base", pin),
                                                      (self.raw, submitted+" ", "base", pin),
                                                      (self.raw, submitted, "other", pin),
                                                      (self.raw, submitted, "base", "different")]:
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    cli.review(raw, proposal, baseline, saved=saved, expected=expected)
            source = task.source

            def changed_lines(root, role, ref, **kw):
                text = source(root, role, ref, **kw)
                if role != "program":
                    return text
                return text.replace("\r\n", "\n") if "\r\n" in text else text.replace("\n", "\r\n")

            with patch.object(task, "source", side_effect=changed_lines):
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    cli.review(self.raw, submitted, "base", saved=saved, expected=pin)
