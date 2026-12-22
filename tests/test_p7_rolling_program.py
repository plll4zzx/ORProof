"""Apply the same Lean proof to exported typed keys and independently replay observed events."""
import json
from itertools import product
from pathlib import Path
from unittest import TestCase

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import load
from core.program import run
from core.wire import REPORT
from formal import kernel
from formal.expected import literal
from formal.stack_machine import Encode
from frontends.task import compile_task
from tests.test_p7_in_place import NAMES as BASE

ROOT = Path(__file__).resolve().parents[1]
TASK = ROOT / "examples/p7/rolling"
LIB = ROOT / "library/p7"
SEGMENT = (
    "Path.nil", "append", "Path.thenDo", "charged", "single", "Keeps.trans",
    "literal", "localRead", "indexed", "observed", "binaryOp", "branch",
    "temp", "transition", "assign", "loopTest", "inputRead",
    "zero", "lookupOutside", "lookupCleared", "fill", "validateAll",
    "paired", "mixed")
ROLLING = (
    "Ready.weightRead", "Ready.fitRead", "Ready.offer", "Ready.test", "Ready.save",
    "execute", "enterColumn", "leaveColumn", "callPath", "Row.afterCall",
    "body", "checkHead", "progress", "clear", "bounds", "finish", "nextRow",
    "Prefix.reset", "Row.next", "itemTest", "fresh", "nextRank",
    "table", "begun", "readWidth", "setup", "computed",
    "Back.temp", "Back.lower", "Back.test", "Back.accept", "Back.headPath",
    "nextBackRank", "Back.dec", "recover", "startBack", "endAt",
    "solves", "uniqueChecked", "allReports",
    "dispatch", "caller", "loop", "blocks", "initCode", "backCode", "actual",
    "data", "verified", "translation", "instanceBinding", "checked", "measured", "contract")
NAMES = BASE + ["ORProof.Segment."+k for k in SEGMENT] + ["ORProof.RollingStep."+k for k in ROLLING]


def task(label, change=None, data=None):
    manifest = load(TASK/(label+"-task.json"))
    docs = {k: (ROOT/ref["path"]).read_text(encoding="utf8") for k, ref in manifest["imports"].items()}
    if data is not None:
        docs["instance"] = json.dumps(data)
        manifest["imports"]["instance"]["sha256"] = kernel.digest(docs["instance"])
    if change is not None:
        before, after = change
        if docs["program"].count(before) != 1:
            raise ValueError("expected unique edit")
        docs["program"] = docs["program"].replace(before, after)
        manifest["imports"]["program"]["sha256"] = kernel.digest(docs["program"])
    return compile_task(None, manifest, documents=docs), docs["instance"]


def source(current, raw, report):
    # Supply data only. Lean reads typed keys and raw inputs itself, and compares
    # its result with the existing encoder before replaying the entire report.
    encoder = Encode(current)
    keys = literal(REPORT.encode(encoder.keys(), "/keys").decode())
    events = literal(REPORT.encode(report, "/observed").decode())
    files = ["InPlace", "StackSegment", "StackStorage", "RollingStep", "RollingRecover"]
    fragments = [(LIB/(name+".lean")).read_text(encoding="utf8") for name in files]
    fragments[1] = fragments[1].removeprefix("import ORProof.StackMachine\n")
    data = f"""
namespace ORProof.RollingStep
open StackMachine
def submitted : Program := readStackMachine {keys} {literal(raw)}
def encoded : Program := {encoder.model()}
def observed : Report := readStackReport {events}
end ORProof.RollingStep
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
"""
    binding = (LIB/"RollingBind.lean").read_text(encoding="utf8")
    return "\n".join(["import ORProof.StackDecode", *fragments, data, binding])


def observed(current):
    result = run(current.revision.program, current.analysis, current.instance)
    return Encode(current).report(result)


class RollingProgram(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.TableLoop", "ORProof.Knapsack",
                    "ORProof.StackDecode", "ORProof.Audit").check_returncode()

    def audit(self, current, raw, report, broken=None):
        status, axioms, log = kernel.audited_module(kernel.ROOT, source(current, raw, report), NAMES)
        if broken is None:
            self.assertEqual(status, "accepted", log[-1800:])
            self.assertTrue(kernel.valid_audit(NAMES, axioms))
        else:
            self.assertNotEqual(status, "accepted")
            self.assertIn("sorryAx", axioms.get("ORProof.RollingStep."+broken, []), log[-1200:])
        return axioms

    def test_program_family_and_observed_reports(self):
        for label in ("pair", "five"):
            with self.subTest(label=label):
                current, raw = task(label)
                self.audit(current, raw, observed(current))

    def test_same_answer_does_not_validate_a_changed_column_procedure(self):
        current, raw = task("five")
        edited = current.revise(load(TASK/"five-forward.json")[0])
        old, new = observed(current), observed(edited)
        self.assertEqual(old["answer"], new["answer"])
        self.assertNotEqual(old["events"], new["events"])
        axioms = self.audit(edited, raw, new, "caller")
        # This local block still agrees, and the edited program really ran.
        for name in ("dispatch", "checked", "translation", "instanceBinding"):
            self.assertEqual(axioms["ORProof.RollingStep."+name], [])
        self.assertIn("sorryAx", axioms["ORProof.RollingStep.verified"])

    def test_wrong_blocks_cannot_reuse_the_family_theorem(self):
        original, raw = task("pair")
        for before, after, theorem in [
                ("w[i] <= c", "w[i] < c", "dispatch"),
                ("best[c] < offer", "best[c] <= offer", "dispatch"),
                ("take[i * stride + c] = 1", "take[c] = 1", "dispatch"),
                ("decreases stride - j", "decreases stride - j + 1", "loop"),
                ("room = room - w[t]", "room = room - 0", "backCode")]:
            with self.subTest(edit=before):
                changed, data = task("pair", (before, after))
                self.assertEqual(raw, data)
                self.assertNotEqual(original.revision.program.id, changed.revision.program.id)
                axioms = self.audit(changed, data, observed(changed), theorem)
                self.assertIn("sorryAx", axioms["ORProof.RollingStep.verified"])
                self.assertEqual(axioms["ORProof.RollingStep.checked"], [])

    def test_report_and_input_are_checked_separately_from_code(self):
        current, raw = task("pair")
        forged = observed(current)
        forged["account"]["total"]["steps"] += 1
        invalid = self.audit(current, raw, forged, "checked")
        self.assertNotIn("sorryAx", invalid["ORProof.RollingStep.verified"])
        _, other = task("five")
        swapped = self.audit(current, other, observed(current), "translation")
        self.assertNotIn("sorryAx", swapped["ORProof.RollingStep.verified"])

    def test_renaming_and_boundary_inputs_keep_the_proof(self):
        original, _ = task("pair")
        for weights, profits, expected, length in [
                ([], [], [], 10), ([0], [1], [1], 27), ([0, 0, 0], [-1, 2, 0], [0, 1, 0], 57)]:
            with self.subTest(weights=weights):
                data = dict(n=len(weights), capacity=0, w=weights, v=profits)
                current, raw = task("pair", ("Rolling()", "Carry()"), data)
                report = observed(current)
                self.assertNotEqual(original.revision.program.id, current.revision.program.id)
                self.assertEqual(report["answer"], [expected])
                self.assertEqual(len(report["events"]), length)
                self.audit(current, raw, report)

    def test_runtime_decisions_and_event_bounds_against_enumeration(self):
        manifest = load(TASK/"five-task.json")
        contract, analysis = [load(ROOT/manifest["imports"][role]["path"]) for role in ("contract", "analysis")]
        current = compile_task(ROOT, manifest)
        tight = set()
        for n in range(5):
            for items in product([(0, -2), (0, 1), (1, 0), (1, 2), (2, 3)], repeat=n):
                weights = [w for w, _ in items]
                values = [v for _, v in items]
                for capacity in range(5):
                    with self.subTest(items=items, capacity=capacity):
                        data = dict(n=n, capacity=capacity, w=weights, v=values)
                        case = current.instance.problem.bind(data)
                        claim = declare_analysis(declare_contract(case.problem, contract, [case]), analysis)
                        result = run(current.revision.program, claim, case)
                        self.assertEqual(result["status"], "execution_checked")
                        # The reference never reads the program's recurrence or restoration marks.
                        vectors = (x for x in product((0, 1), repeat=n)
                                   if sum(w*j for w, j in zip(weights, x)) <= capacity)
                        best = min(vectors, key=lambda x: (-sum(v*j for v, j in zip(values, x)), x[::-1]))
                        self.assertEqual(result["output"]["point"]["x"], list(best))
                        length = len(result["trace"])
                        self.assertEqual(length, result["counts"]["steps"])
                        lo, hi = n*(5*(capacity+1)+8)+10, n*(8*(capacity+1)+9)+10
                        self.assertLessEqual(lo, length)
                        self.assertLessEqual(length, hi)
                        if lo < hi:
                            if length == lo:
                                tight.add("lower")
                            if length == hi:
                                tight.add("upper")
        self.assertEqual(tight, {"lower", "upper"})
