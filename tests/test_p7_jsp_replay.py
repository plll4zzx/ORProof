"""Check real receipts, preserving initial failures, retests and trust boundaries."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.program.implementation import interpreter
from tests.p7 import jsp_replay as jsp
from tests.p7.evidence import Mismatch, read_report
from tests.p7.jsp_replay import (BARRIERS, RECEIPTS, intervals, reconcile, reconstruct)


class ReportInput(TestCase):
    def test_exact_archive_inventory_with_domain_observer(self):
        current = interpreter()
        sources = jsp.archive_sources(current)
        additions = {"problem/definedness.py", "analysis/scopes.py", "program/draft.py",
                     "analysis/polynomial.py", "analysis/histories.py", "analysis/bellman.py",
                     "analysis/decomposition.py", "analysis/timing.py", "analysis/path_execution.py"}
        self.assertEqual(set(current["sources"])-set(sources), additions)
        # Rebuild the historical inventory as data. Never change the running interpreter.
        original = read_report(RECEIPTS/"jsp-report.json")[0]["host"]["python"]
        manifest = dict(engine=current["engine"], version=original, sources=sources)
        self.assertEqual(jsp.identity("python-interpreter.v1", manifest), jsp.ARCHIVE_RUNTIME)
        self.assertNotEqual(jsp.identity("python-interpreter.v1", dict(manifest, version="different")),
                            jsp.ARCHIVE_RUNTIME)
        revised = {"analysis/spec.py", "analysis/evidence.py", "program/runtime.py"}
        hamming = {"contracts/check.py", "search/neighborhood.py"}
        revised.update(hamming)
        for path in revised:
            edits = jsp.relocation.HAMMING_EDITS if path in hamming else jsp.relocation.VECTOR_FOLD_EDITS
            old, new = edits["core/"+path]
            self.assertEqual((sources[path],current["sources"][path]), (old,new))
            with self.assertRaisesRegex(Mismatch, path):
                jsp.archive_sources(dict(current, sources={**current["sources"], path:old}))
        for path in sorted(additions | revised):
            for new in (None, "0"*64):
                altered = dict(current["sources"])
                del altered[path]
                if new:
                    altered[path] = new
                with self.subTest(path=path, new=new), self.assertRaisesRegex(Mismatch, path):
                    jsp.archive_sources(dict(current, sources=altered))
        for previous in jsp.relocation.HISTORY_POLICIES_EDITS["core/analysis/scopes.py"]:
            mixed = {**current["sources"], "analysis/scopes.py": previous}
            with self.assertRaisesRegex(Mismatch, "analysis/scopes"):
                jsp.archive_sources(dict(current, sources=mixed))

    def test_project_only_reviewed_interpreter_sources(self):
        program = jsp.PROGRAMS["cyclic"]
        data = jsp.jobs.read_fixture(jsp.MANIFEST["instances"][0])
        trace = jsp.run(program,jsp.TASK,jsp.MODEL.bind(data),fuel=jsp.BUDGET,limit=1)
        original = deepcopy(trace["implementation"])
        projected = jsp.archive_trace(program,trace)
        self.assertEqual(trace["implementation"],original)
        self.assertNotEqual(projected,jsp.identity("execution",trace))
        host = interpreter()
        for name in ("program/draft.py","analysis/scopes.py","problem/definedness.py","program/runtime.py","program/new.py"):
            changed = dict(host,sources={**host["sources"],name:"0"*64})
            with patch.object(jsp,"interpreter",return_value=changed), self.assertRaises(Mismatch):
                jsp.archive_trace(program,trace)
        trace["implementation"]["runtime"] = jsp.ARCHIVE_RUNTIME
        with self.assertRaisesRegex(Mismatch,"implementation"):
            jsp.archive_trace(program,trace)

    def test_only_strict_finite_bounded_json(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"report.json"
            for raw in ('{"a":1,"a":2}', '{"s":NaN}', '{"s":1e999}', "[]", "x"*(4*1024*1024+1)):
                path.write_text(raw, encoding="utf8")
                with self.assertRaises(Mismatch):
                    read_report(path)

    def test_event_sweep_requires_every_operation_and_half_open_intervals(self):
        data = dict(jobs=2, machines=2, duration=[2, 1, 1, 2], device=[0, 1, 0, 1])
        self.assertEqual(intervals(data, [0, 2, 2, 3]), (5, 3, 3))
        for x, reason in (([0, 2, 2], "missing"), ([0, 1, 2, 3], "precedence"),
                          ([0, 2, 0, 3], "overlap"), ([False, 2, 2, 3], "domain"),
                          ([0, 2, 2, 2000001], "domain")):
            with self.assertRaisesRegex(Mismatch, reason):
                intervals(data, x)


class JSPReplay(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.primary = read_report(RECEIPTS/"jsp-report.json")[0]
        cls.repair = read_report(RECEIPTS/"jsp-repair.json")[0]
        cls.rebuilt = reconstruct()

    def check(self, primary=None, repair=None, access=None):
        return reconcile(self.rebuilt, self.primary if primary is None else primary,
                         self.repair if repair is None else repair, access)

    def test_real_receipts_from_distinct_revisions(self):
        self.assertNotEqual(self.primary["frozen"]["current"], self.repair["frozen"]["current"])
        result = self.check()
        link = result["trace_binding"]
        self.assertEqual(link["projected"],["primary","repair"])
        self.assertNotEqual(link["current"],link["archived"])
        self.assertEqual([link["current_to_archived"][k] for k in result["decision"]["traces"]],
                         self.repair["decision"]["traces"])
        self.assertEqual(result["access"], dict(primary="unverified", repair="unverified"))
        self.assertEqual(result["primary"]["cyclic"], dict(passed=2, total=6, incomplete=1))
        self.assertEqual(result["primary"]["earliest"], dict(passed=4, total=6, incomplete=1))
        self.assertEqual(result["extended"], dict(passed=2, total=2, incomplete=0))
        self.assertEqual(result["tuning"], dict(passed=19, total=32, incomplete=0))
        self.assertEqual(result["coefficients"], [128, 2])
        self.assertEqual(result["retest"], dict(passed=6, total=6, incomplete=0))
        self.assertFalse(result["claims"]["held_out"])
        self.assertEqual(result["claims"]["program_family"], "open")
        rows = result["attempts"]
        self.assertEqual(len(rows), 52)
        extra = [r for r in rows if r["phase"] == "extended"]
        self.assertTrue(all(r["input"] == "ta71" and r["fuel"] == 12000000 for r in extra))
        self.assertEqual(sorted(r["makespan"] for r in extra), [6036, 6999])
        original, = (r for r in rows if r["input"] == "dmu41" and r["candidate"] == "earliest")
        self.assertEqual((original["status"], original["makespan"], original["lower"],
                          original["twice_window"]), ("miss", 4516, 2193, True))

    def test_missing_timeout_changed_order_or_swapped_retest(self):
        bad = deepcopy(self.primary)
        bad["jobs"].pop(2)
        with self.assertRaisesRegex(Mismatch, "/primary/jobs:"):
            self.check(primary=bad)
        bad = deepcopy(self.primary)
        bad["jobs"][3]["primary"]["earliest"] = self.repair["retest"]["dmu41"]
        with self.assertRaisesRegex(Mismatch, "/primary/jobs/3/primary/earliest/program"):
            self.check(primary=bad)
        bad = deepcopy(self.primary)
        bad["jobs"].reverse()
        with self.assertRaisesRegex(Mismatch, "/primary/jobs/0/id"):
            self.check(primary=bad)

    def test_tampering_with_receipts_or_proofs(self):
        changes = [
            ("primary", "jobs/0/primary/cyclic/trace", self.rebuilt[1]["jobs"][0]["primary"]["cyclic"]["trace"]),
            ("repair", "decision/id", self.rebuilt[2]["decision"]["id"]),
            ("primary", "b03/controls/0/transfer/round_run/implementation/id", "other"),
            ("primary", "b03/controls/0/transfer/dual_run/implementation/runtime", "other"),
            ("primary", "jobs/3/primary/earliest/lower", 2839),
            ("primary", "jobs/2/extended/cyclic/fuel", 2000000),
            ("primary", "jobs/0/primary/cyclic/actions/0", False),
            ("primary", "jobs/1/primary/earliest/point/x/0", -1),
            ("primary", "jobs/2/primary/earliest/diagnostic/code", "timeout"),
            ("primary", "jobs/3/controls/0/window/lower", 3000),
            ("primary", "proof/source", "untrusted content"),
            ("primary", "b03/controls/0/proof/status", "trusted"),
            ("primary", "blind", 0),
            ("primary", "task", "different"),
            ("repair", "held_out", True),
            ("repair", "scope", "blind"),
            ("repair", "family", "proved"),
            ("repair", "decision/selected", "different"),
            ("repair", "trials/0/run/counts/reads", 0),
            ("repair", "trials/0/revision/patch/edits/0/expression/0", "-"),
            ("repair", "retest/ta01/trace", "different"),
        ]
        for role, path, value in changes:
            with self.subTest(path=path):
                bad = deepcopy(getattr(self, role))
                obj = bad
                *parents, key = path.split("/")
                for part in parents:
                    obj = obj[int(part)] if isinstance(obj, list) else obj[part]
                obj[int(key) if isinstance(obj, list) else key] = value
                with self.assertRaises(Mismatch) as err:
                    self.check(**{role: bad})
                self.assertEqual(err.exception.path, f"/{role}/{path}")

    def test_grid_requires_losing_and_tied_candidates(self):
        ties = [i for i, v in enumerate(self.repair["trials"]) if v["run"].get("makespan") == 4109]
        self.assertEqual(len(ties), 3)
        for index in ties:
            bad = deepcopy(self.repair)
            bad["trials"].pop(index)
            with self.assertRaisesRegex(Mismatch, "/repair/trials:"):
                self.check(repair=bad)
        bad = deepcopy(self.repair)
        bad["trials"][0], bad["trials"][1] = bad["trials"][1], bad["trials"][0]
        with self.assertRaisesRegex(Mismatch, "/repair/trials/0/"):
            self.check(repair=bad)

    def test_access_order_is_not_attestation(self):
        for role, events in BARRIERS.items():
            for i in range(len(events)):
                with self.assertRaisesRegex(Mismatch, "/access/"):
                    self.check(access={role: events[:i]+["references_opened"]})
            self.assertEqual(self.check(access={role: events})["access"][role], "unverified")
            result = self.check(access={role: events+["references_opened"]})
            self.assertEqual(result["access"][role], "order_consistent_unattested")

    def test_unknown_fields_versions_or_drift(self):
        for raw in (dict(self.primary, command="ignored"), dict(self.primary, schema="v0"),
                    dict(self.primary, frozen=dict(self.primary["frozen"], current="changed"))):
            with self.assertRaises(Mismatch):
                self.check(primary=raw)
        frozen, main, repair, mapping = self.rebuilt
        changed = deepcopy(frozen)
        del changed["additions"]["examples/p7/jobs/budgeted.orp"]
        with self.assertRaisesRegex(Mismatch, "budgeted.orp"):
            reconcile((changed, main, repair, mapping), self.primary, self.repair)
