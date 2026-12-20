"""Exercise revocation through live Agent requests, the method DAG and Lean sessions."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.agent import Workspace
from core.math import Diagnostic
from core.method_runs import Dependencies
from core.recheck import Review
from core.synthesis.branch_methods import METHOD, RULE, SPLIT, catalog
from formal import loops
from formal.incremental import Modules
from formal.instances import Session
from formal.receipts import index
from frontends import proofs
from tests.test_agent import message
from tests.test_recheck import EX, SPEC, check, scalar


ZERO = dict(modules=0)


class AgentEvidence(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.space = scalar()
        cls.review = Review(SPEC, Modules())
        with patch("formal.incremental.loops.check_generated", wraps=loops.check_generated) as backend:
            cls.initial = cls.review.check(cls.space.task, cls.space.seed, [], {})
            backend.assert_called_once()
        if cls.initial["status"] != "proved":
            raise AssertionError(cls.initial["pending"])

    def test_policy_changes_break_continuity(self):
        changed = deepcopy(SPEC)
        changed["analysis"]["trust"] = "exact_finite"
        for space, rules in [(scalar(changed), []), (self.space, [dict(name="test", version="2")])]:
            engine = deepcopy(self.review.prover)
            first = engine.check(space.seed.program, space.task, rules, cold=False, budget=0)
            self.assertIn(first["status"], ("open", "unknown"))
            later = engine.check(self.space.seed.program, self.space.task, [], cold=False, budget=0)
            self.assertEqual(later["reason"], "budget")
            self.assertNotIn("reused_from", later)

    def test_backend_timeout_disables_agent_reuse_until_reproved(self):
        host = Workspace(self.space, review=Review(SPEC, Modules()))
        start = host.handle(message("inspect"))
        self.assertEqual(check(host, start)["status"], "proved")
        with patch("formal.loops.build", side_effect=subprocess.TimeoutExpired("lake", 1)):
            audit = check(host, start, mode="audit")
        self.assertEqual(audit["status"], "incomplete")
        self.assertEqual(audit["audit"]["status"], "inconclusive")
        self.assertEqual(audit["audit"]["cold"]["proof"]["reason"], "backend_timeout")
        self.assertEqual(audit["resources"]["reused"], 7)
        self.assertIsNotNone(audit["ticket"])
        retry = check(host, start, limits=ZERO)
        self.assertEqual((retry["status"], retry["resources"]["reused"]), ("unknown", 0))
        self.assertEqual(check(host, start)["resources"]["kernel_calls"], 1)
        self.assertEqual(check(host, start, limits=ZERO)["resources"]["reused"], 7)

    def test_forged_backend_report_never_authorizes_reuse(self):
        s = self.space
        graph, source = loops.generate(s.seed.program, s.task)
        receipt = self.initial["proof"]["receipt"]
        report = dict(graph=graph, target_source=source, status="kernel_loop_checked",
                      program_theorem="proved", diagnostic_goals=[], receipt=receipt,
                      toolchain=receipt["backend"]["environment"], axioms=receipt["backend"]["axioms"])
        for change in ("receipt", "scope", "source", "missing", "axiom", "duplicate", "version", "status"):
            with self.subTest(change=change):
                bad = deepcopy(report)
                root = graph["root"]
                if change == "receipt":
                    bad["receipt"]["backend"]["goal"] = "another goal"
                elif change == "scope":
                    bad["graph"]["scope"]["task"] = "another task"
                elif change == "source":
                    bad["target_source"] += "\n-- unrelated"
                elif change == "missing":
                    del bad["axioms"][root]
                elif change == "version":
                    bad["toolchain"] = "wrong"
                elif change == "status":
                    bad["status"] = "open"
                else:
                    bad["axioms"][root] = ["sorryAx"] if change == "axiom" else ["propext"]*2
                if change != "receipt":
                    bad["receipt"] = index(bad)
                prover = Modules()
                with patch("formal.loops.check_generated", return_value=bad):
                    result = prover.check(s.seed.program, s.task, [], cold=False, budget=1)
                self.assertEqual((result["status"], result["reason"]), ("unknown", "invalid_evidence"))
                self.assertNotIn("receipt", result)
                self.assertTrue(all(g["status"] == "open" for g in result["goals"]))
                again = prover.check(s.seed.program, s.task, [], cold=False, budget=0)
                self.assertEqual(again["reason"], "budget")

    def test_cold_failure_and_damaged_live_receipt(self):
        s = self.space
        for exc, reason in [(OSError("offline"), "backend_error"),
                            (subprocess.TimeoutExpired("lean", 1), "backend_timeout")]:
            prover = deepcopy(self.review.prover)
            with patch("formal.loops.check_generated", side_effect=exc):
                failed = prover.check(s.seed.program, s.task, [], cold=True, budget=1)
            self.assertEqual(failed["reason"], reason)
            self.assertEqual(prover.check(s.seed.program, s.task, [], cold=False, budget=0)["reason"], "budget")
        damaged = deepcopy(self.review.prover)
        damaged._previous["receipt"]["backend"]["axioms"].clear()
        self.assertEqual(damaged.check(s.seed.program, s.task, [], cold=False, budget=0)["reason"], "budget")

    def test_success_without_transcript_fails_cold_audit(self):
        s = self.space
        engine = deepcopy(self.review)
        axioms = self.initial["proof"]["receipt"]["backend"]["axioms"]
        with patch("formal.loops.check_module", return_value=("accepted", axioms, "")):
            run = engine.check(s.task, s.seed, [], dict(mode="audit"))
        self.assertEqual(run["status"], "incomplete")
        self.assertEqual(run["audit"]["cold"]["proof"]["reason"], "invalid_evidence")
        self.assertEqual(engine.check(s.task, s.seed, [], dict(limits=ZERO))["status"], "unknown")


def construct(batch):
    # Two independent tasks rely on the same transitive dependency. Only B has a fallback.
    graph = batch.graph
    for name, parent in [("A", METHOD), ("B", METHOD), ("backup", SPLIT)]:
        claim = "A" if name == "A" else "B"
        theorem = "proof" + name
        source = f"import ORProof.Audit\ntheorem {theorem} : True := by trivial\nrun_cmd ORProof.audit `{theorem}\n"
        batch.application(name, claim, dict(task=claim), iter(["entry/"+parent]),
                          lambda: (source, [theorem]), [])
    graph.resolve("A", "A", iter(["A"]))
    graph.resolve("B", "B", iter(["B", "backup"]))


class DependenciesAndReplay(TestCase):
    def test_host_withdrawal_survives_empty_request_and_diamond(self):
        graph = Dependencies(catalog([RULE]))
        graph.add("proof", "proof", "1", [RULE])
        graph.add("shared", "instance", "1", ["proof", METHOD])
        graph.add("other", "instance", "1", [SPLIT])
        for extra in ([], [METHOD], [RULE]):
            impact = graph.impact(dict(withdrawn=extra, replace={}))
            self.assertEqual(impact["invalidated"], ["shared"])
            self.assertEqual(impact["retained"], ["other"])
            self.assertEqual(impact["causes"]["shared"], sorted(set([RULE]+extra)))

    def test_cross_task_withdrawal_and_independent_backup(self):
        session = Session()
        original = session.check(catalog(), construct)
        self.assertEqual(original["status"], "proved")
        changed = session.check(catalog([RULE]), construct, checks=0)
        self.assertEqual(changed["work"]["blocked"], ["A", "B"])
        self.assertEqual(changed["work"]["reused"], ["backup"])
        self.assertEqual(changed["goals"]["A"]["status"], "open")
        self.assertEqual(changed["goals"]["B"]["selected"], "backup")
        self.assertEqual(changed["impact"]["before"]["entry/"+METHOD], ["A", "B"])
        self.assertNotIn("backup", changed["impact"]["after"])
        self.assertEqual(changed["impact"]["after"]["B"], [])
        restored = session.check(catalog(), construct, checks=0)
        self.assertEqual(restored["work"]["deferred"], ["A", "B"])
        fresh = session.check(catalog(), construct, checks=2)
        self.assertEqual(fresh["work"]["checked"], ["A", "B"])
        self.assertEqual(fresh["work"]["reused"], ["backup"])
        self.assertEqual(fresh["goals"], original["goals"])
        self.assertEqual(fresh["nodes"], Session().check(catalog(), construct, cold=True)["nodes"])

    def test_batch_rejects_incomplete_audit_and_backend_failures(self):
        with patch("formal.instances.build", return_value="test"):
            for result, reason in [(("accepted", {}, ""), "invalid_evidence"),
                                   (("accepted", {"proofA": []}, ""), "invalid_evidence"),
                                   (("accepted", {"proofA": ["sorryAx"]}, ""), "invalid_evidence"),
                                   (None, "invalid_evidence"), (OSError(), "backend_error"),
                                   (subprocess.TimeoutExpired("lean", 1), "backend_timeout")]:
                session = Session()
                with patch("formal.instances.check_module", side_effect=[result]*3):
                    failed = session.check(catalog(), construct)
                self.assertEqual(failed["status"], "incomplete")
                self.assertEqual(failed["nodes"]["A"]["reason"], reason)
                self.assertEqual(failed["goals"]["A"]["status"], "unknown")
                again = session.check(catalog(), construct, checks=0)
                self.assertEqual(again["work"]["reused"], [])

    def test_revocation_survives_aborted_revision(self):
        session = Session()
        original = session.check(catalog(), construct)
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            session.check(catalog([RULE]), lambda batch: None)
        restored = session.check(catalog(), construct, checks=0)
        self.assertEqual(restored["work"]["deferred"], ["A", "B"])
        self.assertEqual(restored["work"]["reused"], ["backup"])
        self.assertEqual(restored["goals"]["B"]["selected"], "backup")
        self.assertEqual(original["goals"]["B"]["selected"], "B")

    def test_unavailable_sources_and_backend_have_explicit_reasons(self):
        for exc, reason in [(OSError(), "backend_unavailable"),
                            (subprocess.TimeoutExpired("lake", 1), "backend_timeout")]:
            with patch("formal.instances.build", side_effect=exc):
                report = Session().check(catalog(), construct)
            self.assertEqual(report["nodes"]["A"]["reason"], reason)
            self.assertEqual(report["work"]["checked"], [])

        def missing(batch):
            batch.application("missing", "goal", {}, [], lambda: self.fail("missing source"),
                              ["absent-application-source.lean"])
            batch.graph.resolve("goal", "goal", ["missing"])

        with patch("formal.instances.build", return_value="test"):
            row = Session().check(catalog(), missing)
        self.assertEqual(row["nodes"]["missing"]["reason"], "source_unavailable")
        self.assertEqual(row["goals"]["goal"]["status"], "unknown")

    def test_history_mismatch_is_top_level_conflict(self):
        with TemporaryDirectory() as tmp:
            args = ["proofs", "--plan", str(EX/"proofs/local.json")]
            for name, file in [("metric", "distance"), ("line", "line"), ("shorten", "shortcut")]:
                args += ["--input", name, str(EX/"structures"/(file+".json"))]
            with patch("sys.argv", args), redirect_stdout(StringIO()) as stream:
                self.assertEqual(proofs.main(), 0)
            original = json.loads(stream.getvalue())
            old = Path(tmp)/"saved.json"
            original["revisions"][0]["nodes"]["apply/example/myShortcut@1"]["parents"] = []
            old.write_text(json.dumps(original))
            with patch("sys.argv", args+["--replay", str(old)]), redirect_stdout(StringIO()) as stream:
                self.assertEqual(proofs.main(), 1)
            result = json.loads(stream.getvalue())
            self.assertEqual(result["status"], "conflict")
            self.assertEqual(result["replay"]["rebuilt_status"], "proved")
            self.assertEqual(result["replay"]["changed"], ["/revisions/0/nodes"])
