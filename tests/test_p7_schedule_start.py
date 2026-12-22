"""Instantiate the simulation proof with the real typed keys, never a sample trace."""
import json
import re
from unittest import TestCase

from core.program import run
from core.wire import REPORT
from formal import family_graph, kernel
from formal.expected import literal
from formal.stack_paths import Encode
from tests.test_move_first import HOST, P, TEXT, compile_program

FILES = {
    "StackSegment.lean": "9a41e1d7fde3e56cb1220ff95a2853a43e0ba81efe6169cbe404818d35b71e27",
    "StackAggregates.lean": "559bc6e1b4440d4df6216548e14e5ea058646a3c161845baf88c676c22943f02",
    "ScheduleStart.lean": "4026b87a90dd6f9569bc317d499ca1c27d1002e37f97324ecf6005d9f8238b4d",
}
NS = "ORProof.ScheduleStack."
IMPORTS = ("ORProof.StackDecode", "ORProof.Allocation", "ORProof.FamilyAudit")


def binding(src):
    program = compile_program(src)
    inputs = dict(n=0, p=[])
    enc = Encode.from_program(program, P.bind(inputs))
    ir = literal(REPORT.encode(enc.keys(), "/keys").decode())
    data = literal(json.dumps(inputs))
    return f"""
namespace ORProof.ScheduleStack
open StackMachine
def submitted : Program := readStackMachine {ir} {data}
theorem encoding : submitted = {enc.model()} := rfl
end ORProof.ScheduleStack
run_cmd ORProof.audit `ORProof.ScheduleStack.encoding
"""


def module(src):
    fragments = []
    for name, pin in FILES.items():
        proof = (family_graph.LIB/name).read_text(encoding="utf8")
        if kernel.digest(proof) != pin:
            raise ValueError("unreviewed proof: "+name)
        fragments.append(proof)
    code = "".join("import "+name+"\n" for name in IMPORTS)
    code += "set_option maxHeartbeats 20000000\nset_option maxRecDepth 20000\n"
    for proof in fragments[:2]:
        code += "\n".join(line for line in proof.splitlines() if not line.startswith("import "))+"\n"
    code += binding(src)+fragments[2]+"""
run_cmd ORProof.audit `ORProof.Allocation.scanSound
namespace ORProof.ScheduleStack
open StackMachine Segment Indexed
def expected : Prop := ∀ {n : Nat} {v : Vec}, 0 < n →
  ∃ s t es j, start (program n v) = some s ∧ Runs (program n v) s es t ∧
    t.stack = [place n v j] ∧ Valid (program n v) t ∧ Allocation.selected n v j
end ORProof.ScheduleStack
"""
    names = re.findall(r"^run_cmd ORProof.audit `([.\w]+)", code, re.M)
    code += "run_cmd ORProof.familyAudit `"+NS+"expected `"+NS+"selectionFromStart ["
    return code+",".join("`"+x for x in names)+"]\n", names


class ScheduleStart(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", *IMPORTS).check_returncode()

    def test_formula_and_selected_job_are_bound_to_the_current_stack(self):
        source, names = module(TEXT)
        status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
        self.assertEqual(status, "accepted", log[-1800:])
        self.assertEqual(set(axioms), set(names))
        prefix = "ORPROOF_CLOSURE "+NS+"selectionFromStart "
        closure, = [line.removeprefix(prefix).split(",") for line in log.splitlines()
                    if line.startswith(prefix)]
        for rule in ("peakZero", "total", "ceiling", "simulate", "loopTest"):
            self.assertIn("ORProof.Segment."+rule, closure)
        self.assertIn("ORProof.Allocation.scanSound", closure)
        for name in ("prepare", "compute", "entered", "testHead", "iterateScan", "selected"):
            self.assertIn(NS+name, closure)

    def test_wrong_divisor_threshold_and_parallel_write_cannot_reuse_the_proof(self):
        for old, new, failure in [
            ("p[k]), 2)", "p[k]), 3)", "compute"),
            ("2 * bound < 3", "2 * bound <= 3", "iterateScan"),
            ("first = k, k = n", "first = 0, k = n", "iterateScan"),
        ]:
            with self.subTest(replacement=new):
                self.assertEqual(TEXT.count(old), 1)
                source, names = module(TEXT.replace(old, new))
                status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
                self.assertNotEqual(status, "accepted")
                self.assertEqual(axioms[NS+"encoding"], [])
                self.assertIn("sorryAx", axioms[NS+failure], log[-1200:])
                self.assertIn("sorryAx", axioms[NS+"selectionFromStart"])

    def test_equal_threshold_changes_the_first_job(self):
        jobs = [1,2,3]
        case = P.bind(dict(n=len(jobs), p=jobs))
        bound = max(max(jobs), (sum(jobs)+1)//2)
        for src, job in [(TEXT,2), (TEXT.replace("2 * bound < 3", "2 * bound <= 3"),1)]:
            result = run(compile_program(src), HOST, case)
            choice, = [value for event in result["trace"]
                       for slot, _, value in event.get("assignments", []) if slot == "@5"]
            self.assertEqual(choice, job)
            self.assertEqual(3*jobs[choice] > 2*bound, src == TEXT)
