"""Selection invariants, independent kernel replay, and single-use held-out evaluation."""
from copy import deepcopy
from dataclasses import replace
from fractions import Fraction
import json
from pathlib import Path
from contextlib import closing
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity, load
from core.program import lower
from core.synthesis.evaluation import Experiment, _means, rank, validate
from core.synthesis.rounds import Round
from frontends.select import experiment
from library.schedule_search import schedule_queue, schedule_space
from tests.test_synthesis import BAD, EMPTY, EQUAL, EX, ROOT, SCAN, SEED, TASK

TRAINING = (BAD, EQUAL, EMPTY)
PATCHES = [SCAN, load(EX/"synthesis/constant.patch.json")]
POLICY = load(EX/"synthesis/evaluation.json")
HELD = load(EX/"synthesis/holdout.json")


def fixture(task, checkpoint, revisions):
    """Isolate protocol tests from Lean. Only the CLI test exercises real admission."""
    return {rev.id: dict(status="proved", task=task.id, program=rev.program.id)
            for rev in revisions.values()}


def make(policy=POLICY, training=TRAINING, patches=PATCHES, certify=fixture):
    queue = schedule_queue(schedule_space(TASK, SEED), training, patches, **validate(policy, TASK))
    return Experiment(queue, policy, certify, "test_only")


def with_limits(**changes):
    return dict(POLICY, limits=dict(POLICY["limits"], **changes))


class Selection(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Path(temp.name)/"rounds.sqlite"

    def session(self, **options):
        return Round(self.db, "test", make(**options))

    def cli(self, action, *args, code=0):
        proc = subprocess.run([sys.executable, "-B", "-m", "frontends.select", action, "--round", "real",
                               "--db", str(self.db), *args], cwd=ROOT, capture_output=True)
        self.assertEqual(proc.returncode, code, (proc.stderr, proc.stdout[:400]))
        return json.loads(proc.stdout)

    def test_kernel_freeze_then_evaluate(self):
        frozen = self.cli("freeze", "--held-out", "missing.json", "--full")["freeze"]
        self.assertEqual(frozen["spent"], 5)
        self.assertEqual(list(frozen["excluded"].values()), ["refuted"]*3)
        self.assertEqual(set(frozen["ranking"]), set(frozen["proofs"]))
        winner, other = frozen["ranking"]
        self.assertEqual(frozen["selected"], [winner])
        for key, reads in ((winner, 338), (other, 347)):
            proof = frozen["proofs"][key]
            self.assertEqual(proof["status"], "proved")
            self.assertEqual(proof["task"], TASK.id)
            self.assertEqual(proof["evidence"]["status"], "kernel_derivation_checked")
            self.assertEqual(proof["evidence"]["program_upper"], {"rat": [4, 3]})
            self.assertEqual(frozen["scores"][key], dict(objective={"rat": [2, 1]}, reads={"rat": [reads, 3]}))
        result = self.cli("evaluate", "--full")
        self.assertEqual(result["freeze"], frozen)
        self.assertEqual(result["status"], "evaluated")
        self.assertEqual(result["evaluation"]["inputs"], HELD)
        self.assertEqual(list(result["evaluation"]["results"]), [winner])
        self.assertEqual(result["evaluation"]["results"][winner]["metrics"]["objective"], {"rat": [17, 3]})
        self.assertEqual(self.cli("evaluate", code=1)["diagnostic"]["code"], "E_ROUND")
        program = self.cli("replay", "--emit-program", "--held-out", "missing.json")
        self.assertEqual(lower(TASK.contract.problem, program).id, frozen["proofs"][winner]["program"])

    def test_metrics_weight_instances_once_and_respect_direction(self):
        rows = [dict(paths=[dict(objective=v, counts=dict(reads=v)) for v in values])
                for values in ([1, 2, 5], [2])]
        self.assertEqual(_means(rows, ["objective", "reads"], "maximize"),
                         dict(objective=Fraction(3, 2), reads=Fraction(7, 2)))
        scores = {k: dict(objective=v, reads=c) for k, v, c in
                  (("b", 3, 6), ("a", 3, 6), ("c", 2, 4), ("d", 1, 7))}
        self.assertEqual(rank(POLICY, "maximize", scores), (["a"], ["a", "b", "c", "d"]))
        self.assertEqual(rank(dict(POLICY, comparison="pareto"), "maximize", scores),
                         (["a", "b", "c"], None))
        all_policy = dict(POLICY, comparison="all", metrics=[])
        frozen, _ = make(all_policy).freeze()
        self.assertEqual(frozen["selected"], sorted(frozen["scores"]))
        self.assertIsNone(frozen["ranking"])
        self.assertEqual(list(frozen["scores"].values()), [{}, {}])

    def test_disjoint_inputs_and_fixed_metrics(self):
        for changes in (dict(held_out=POLICY["training"]), dict(training=[]),
                        dict(training=[BAD.id]*2), dict(task="changed"),
                        dict(metrics=["reads", "reads"]), dict(metrics=["runtime"]),
                        dict(metrics=[]), dict(comparison="all"), dict(aggregation="mean"),
                        dict(limits=dict(POLICY["limits"], candidates=True))):
            with self.subTest(changes=changes), self.assertRaises(Diagnostic):
                make(dict(POLICY, **changes))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            make(training=TRAINING[::-1])
        with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
            make().inputs(HELD[::-1])

    def test_only_proved_complete_candidates_can_enter(self):
        def unavailable(*args):
            return {}
        for name, policy, verifier in (("unproved", POLICY, unavailable), ("fuel", with_limits(fuel=1), fixture),
                                       ("paths", with_limits(paths=1), fixture),
                                       ("zero", with_limits(candidates=0), fixture)):
            session = Round(self.db, name, make(policy, certify=verifier))
            result = session.start(lambda: self.fail("must not open held-out values"))
            self.assertEqual(result["status"], "no_proved_candidate")
            self.assertFalse(result["freeze"]["scores"])
            self.assertEqual(result["freeze"]["class_infeasibility"], "open")
        prefix, _ = make(with_limits(candidates=4)).freeze()
        self.assertEqual(prefix["stop"], "candidate_budget")
        self.assertEqual(len(prefix["remaining"]), 1)
        self.assertEqual(len(prefix["selected"]), 1)
        self.assertNotIn(prefix["remaining"][0], prefix["scores"])

    def test_no_sufficient_parameter_keeps_class_open(self):
        task = replace(TASK, contract=replace(TASK.contract, guarantees=(
            replace(TASK.guarantee, amount=Fraction(5, 4)),)))
        space = schedule_space(task, SEED)
        proposal = dict(SCAN, base=space.seed.id, task=task.id)
        plan = experiment(task, (EMPTY,), SEED, [proposal], dict(POLICY, task=task.id, training=[EMPTY.id]))
        decision, _ = plan.freeze()
        self.assertEqual(decision["outcome"], "no_proved_candidate")
        self.assertIn("no_sufficient_parameter", decision["excluded"].values())
        self.assertEqual(decision["class_infeasibility"], "open")
        self.assertFalse(decision["selected"])

    def test_no_retuning_or_repeated_evaluation(self):
        session = self.session()

        def read():
            self.assertEqual(self.session()._read()[0], "frozen")
            return HELD
        report = session.start(read)
        self.assertEqual(self.session().replay(), dict(report, replayed=True))
        for change in (dict(policy=with_limits(candidates=4)), dict(patches=[SCAN]),
                       dict(policy=dict(POLICY, metrics=["reads", "objective"])),
                       dict(policy=dict(POLICY, held_out=POLICY["held_out"][::-1]))):
            with self.subTest(change=change), self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
                self.session(**change).start()
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            self.session().evaluate(lambda: self.fail("used round must not open inputs again"))
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            self.session().start()

    def test_mismatched_input_cannot_replace_frozen_selection(self):
        session = self.session()
        before = session.start()
        with self.assertRaisesRegex(Diagnostic, "E_SPLIT"):
            session.evaluate(lambda: [dict(n=0, p=[])])
        after = session.evaluate(lambda: HELD)
        self.assertEqual(before["freeze"], after["freeze"])

    def test_changing_policy_between_freeze_and_execution_is_rejected(self):
        session = self.session()

        def change():
            session.experiment.policy["metrics"].reverse()
            return HELD
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            session.start(change)
        self.assertEqual(self.session()._read()[0], "frozen")

    def test_failed_admission_and_inconsistent_held_out_observation(self):
        def wrong_subject(*args):
            proofs = fixture(*args)
            for value in proofs.values():
                value["program"] = "unrelated"
            return proofs
        with self.assertRaisesRegex(Diagnostic, "E_SUBJECT"):
            make(certify=wrong_subject).freeze()
        # A simulated faulty authority admits the greedy seed on empty training data.
        policy = dict(with_limits(candidates=1), training=[EMPTY.id], held_out=[BAD.id])
        report = self.session(policy=policy, training=(EMPTY,)).start(lambda: [dict(n=3, p=[1, 1, 2])])
        self.assertEqual(report["status"], "inconsistent")
        key, = report["freeze"]["selected"]
        self.assertEqual(report["evaluation"]["results"][key]["witness"]["status"], "counterexample")

    def test_interruption_does_not_reopen_the_holdout(self):
        session = self.session()
        with patch.object(session.experiment, "_evaluate", side_effect=RuntimeError("interrupted")):
            with self.assertRaises(RuntimeError):
                session.start(lambda: HELD)
        with self.assertRaisesRegex(Diagnostic, "E_ROUND"):
            self.session().evaluate(lambda: HELD)

    def test_tampered_choice_and_observations_fail_replay(self):
        session = self.session()
        original = session.start(lambda: HELD)
        for field in ("selected", "scores", "proofs", "checkpoint", "results"):
            frozen, result = deepcopy(original["freeze"]), deepcopy(original["evaluation"])
            if field == "results":
                result[field] = {}
            else:
                frozen[field] = [] if field == "selected" else {}
                frozen.pop("id")
                frozen["id"] = identity(frozen["schema"], frozen)
                result["freeze"] = frozen["id"]
            with closing(sqlite3.connect(self.db)) as db, db:
                db.execute("UPDATE rounds SET decision=?, outcome=?", (json.dumps(frozen), json.dumps(result)))
            db.close()
            with self.subTest(field=field), self.assertRaises(Diagnostic):
                session.replay()

    def test_incomplete_held_out_run_preserves_decision(self):
        policy = with_limits(paths=4)
        zeros = dict(n=4, p=[0]*4)
        policy["held_out"] = [TASK.contract.problem.bind(zeros).id]
        report = self.session(policy=policy).start(lambda: [zeros])
        self.assertEqual(report["status"], "incomplete")
        key, = report["freeze"]["selected"]
        result = report["evaluation"]["results"][key]
        self.assertEqual(result["status"], "open")
        self.assertNotIn("metrics", result)
        self.assertTrue(result["trials"][0]["frontier"])
