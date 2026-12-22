"""Check bounded queue work against the runtime, trace, and Lean judgments."""
import json
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks.trace import ROOT
from core.math import Diagnostic, load
from formal import kernel, queue_proof
from frontends.task import compile_task
from tests.test_queue import bounded, observe


def task(name="pack-pause", *, limit=None, extra=None):
    manifest = load(ROOT / f"examples/tasks/{name}.json")
    with TemporaryDirectory() as tmp:
        for role, ref in manifest["imports"].items():
            data = (ROOT / ref["path"]).read_bytes()
            if role == "analysis" and limit is not None:
                model = json.loads(data)
                model["computation"]["cost_units"].append("region_work")
                model["computation"]["limits"]["region_work"] = limit
                data = json.dumps(model).encode()
            if role == "problem" and extra is not None:
                model = json.loads(data)
                model["constraints"].append(extra)
                data = json.dumps(model).encode()
            ref["sha256"] = kernel.digest(data.decode())
            path = Path(tmp) / ref["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        return compile_task(Path(tmp), manifest)


class QueueWorkTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT, "build", "ORProof.PolicyThreshold", "ORProof.QueueWork", "ORProof.QueueExec")
        if built.returncode:
            raise AssertionError(built.stdout[-600:])

    def check_trace(self, execution, report):
        # Count only from the event stream, without constructing a search ledger.
        events = execution["output"]["certificate"]["events"]
        pending, children, scans, focuses = 1, 0, 0, 0
        for step in execution["trace"]:
            if step["op"] == "focus":
                focuses += 1
                scans += pending
            if "rule" in step:
                width = len(events[step["rule"]].get("children", []))
                children += width
                pending += width - 1
                self.assertEqual(pending, step["pending"])
        work = report["region_work"]
        self.assertEqual(pending, report["frontier"])
        self.assertEqual((children, scans, focuses), (work["children"], work["scanned"], work["focuses"]))
        self.assertEqual(len(work["intervals"]), children + 1)
        self.assertEqual(work["total"], work["layout"] + sum(work["intervals"]) + children + scans)
        self.assertEqual(work["total"], execution["cost"]["phases"]["compute"]["region_work"])
        self.assertEqual(work["total"], execution["counts"]["region_work"])
        return work

    def test_exact_budget(self):
        c = task(limit=1603)
        x = observe(c)
        q = queue_proof.certify(c, x)
        self.assertEqual(q["execution_theorem"], "generatedTrace")
        self.assertIn("generatedTrace", q["axioms"])
        self.assertIn("ORProof.Queue.Exec.drive_iff", q["axioms"])
        self.assertEqual(q["left"], q["clock_remaining"])
        w = self.check_trace(x, q)
        self.assertEqual((q["steps"], q["limit"], w["total"], w["limit"]), (95, 100, 1603, 1603))
        self.assertEqual((w["layout"], w["children"], w["scanned"]), (15, 14, 44))
        self.assertEqual(w["intervals"], [102] * 15)
        self.assertEqual((w["annotation_bound"], w["scan_bound"]), (243, 12 * 243))
        self.assertEqual((w["scope"], w["interval_meter"]), ("checked_queue_trace", "specialized_expression"))
        self.assertEqual((q["resource_cost"], q["family"], q["interpreter_family"]), ("open",) * 3)
        self.assertTrue({"regionWork", "queueBalance", "workBound", "scanBound", "annotationBound"} <= q["axioms"].keys())

    def test_short_circuit_changes_cost_within_one_run(self):
        c = task("net-flow", extra=["or", ["<=", "flow", 0], ["<=", 0, "buy"]])
        x = observe(c)
        q = queue_proof.certify(c, x)
        w = self.check_trace(x, q)
        self.assertEqual((q["exit"], w["children"], w["scanned"], w["total"]), ("solution", 20, 100, 548))
        self.assertEqual(set(w["intervals"]), {19, 22})
        self.assertEqual(w["max_interval"], 22)
        self.assertEqual(w["limit"], w["ledger_limit"])
        self.assertIsNone(w["machine_limit"])

    def test_static_cap_can_exceed_all_measured_labels(self):
        c = task("net-flow", extra=["or", ["<=", 0, "buy"], ["<", "flow", 1]])
        q = queue_proof.certify(c, observe(c))
        w = q["region_work"]
        self.assertEqual((w["max_interval"], w["interval_cap"]), (19, 22))
        self.assertTrue({"chargeAgreement", "meterMatches", "meterCap", "measuredPeak"} <= q["axioms"].keys())

    def test_equal_total_cannot_hide_misplaced_charges(self):
        c = task("net-flow", extra=["or", ["<=", "flow", 0], ["<=", 0, "buy"]])
        code, names, _ = queue_proof.generate(c, observe(c))
        first = "def intervalCharges : List Nat := [22, 19,"
        self.assertIn(first, code)
        bad = code.replace(first, "def intervalCharges : List Nat := [19, 22,")
        status, axs, log = kernel.check_module(kernel.ROOT, bad, names)
        self.assertNotEqual(status, "accepted")
        for name in ("chargeAgreement", "workBound"):
            self.assertIn("sorryAx", axs[name], log[-1200:])
        for name in ("regionWork", "measuredPeak", "checkedRun"):
            self.assertNotIn("sorryAx", axs[name], log[-1200:])

    def test_no_children_on_pause_or_exclusion(self):
        for c, total in [(bounded(5), 117), (bounded(14, impossible=True), 121)]:
            x = observe(c)
            _, _, q = queue_proof.generate(c, x)
            w = self.check_trace(x, q)
            self.assertEqual((w["children"], w["total"]), (0, total))

    def test_exhaustion_cannot_be_certified(self):
        for limit, steps in [(0, 1), (1602, 87)]:
            c = task(limit=limit)
            x = observe(c)
            self.assertEqual((x["status"], x["diagnostic"]["code"]), ("execution_error", "E_RESOURCE"))
            self.assertEqual(x["counts"]["steps"], steps)
            self.assertGreater(x["counts"]["region_work"], limit)
            self.assertNotIn("output", x)
            with self.assertRaises(Diagnostic) as caught:
                queue_proof.generate(c, x)
            self.assertEqual((caught.exception.code, caught.exception.path), ("E_EVIDENCE", "/exit"))

    def test_replay_and_meter_reject_understatement(self):
        c = task(limit=1603)
        x = observe(c)
        for path in [("counts",), ("cost", "phases", "compute")]:
            wrong = deepcopy(x)
            row = wrong
            for key in path:
                row = row[key]
            row["region_work"] -= 1
            with self.assertRaises(Diagnostic):
                queue_proof.generate(c, wrong)
        with self.assertRaises(Diagnostic):
            queue_proof.generate(task(limit=1602), x)
        x["counts"]["region_work"] -= 1
        with patch.object(queue_proof, "replay", return_value=x), self.assertRaises(Diagnostic) as caught:
            queue_proof.generate(c, x)
        self.assertEqual(caught.exception.path, "/counts/region_work")

    def test_kernel_recomputes_children_scans_limit_and_peak(self):
        c = bounded(14)
        code, names, _ = queue_proof.generate(c, observe(c))
        body = code[code.index("theorem regionWork :"):code.index("theorem workBound :")]
        for name, old, new in [
            ("badChildren", "length = 2 ∧", "length = 1 ∧"),
            ("badScan", "Work.scans 1 steps = 1", "Work.scans 1 steps = 0"),
            ("badLimit", "324 ≤ 3000000", "324 ≤ 323"),
        ]:
            self.assertIn(old, body)
            code += body.replace("regionWork", name).replace(old, new)
            code += f"run_cmd ORProof.audit `{name}\n"
            names.append(name)
        self.assertIn("intervalCharges.foldl max 0 = 102", code)
        code = code.replace("intervalCharges.foldl max 0 = 102", "intervalCharges.foldl max 0 = 101")
        code = code.replace("intervalMeter.cap = 102", "intervalMeter.cap = 101")
        status, axs, log = kernel.check_module(kernel.ROOT, code, names)
        self.assertNotEqual(status, "accepted")
        for name in ("badChildren", "badScan", "badLimit", "measuredPeak", "meterCap", "workBound"):
            self.assertIn("sorryAx", axs[name], log[-1200:])
        for name in ("checkedRun", "regionWork", "queueBalance"):
            self.assertNotIn("sorryAx", axs[name], log[-1200:])
