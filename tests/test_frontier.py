"""Conditional search proofs and concrete region checks must fail independently."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.dependencies import program_graph
from core.math import Diagnostic, load
from core.program import run
from formal import box_trace, kernel
from formal.local_proofs import LocalSession, environment
from frontends.task import compile_task, source

ROOT = Path(__file__).resolve().parents[1]
BOXES = load(ROOT/"examples/tasks/pack-boxes.json")
TEXT = source(ROOT, "program", BOXES["imports"]["program"])


def task(text=TEXT, *, minimize=False):
    manifest = deepcopy(BOXES)
    if minimize:
        manifest = load(ROOT/"examples/tasks/schedule.json")
        manifest["editable"] = []
        manifest["imports"]["program"] = deepcopy(BOXES["imports"]["program"])
    with TemporaryDirectory() as work:
        root = Path(work)
        for role, ref in manifest["imports"].items():
            value = text if role=="program" else source(ROOT, role,ref)
            ref["sha256"] = kernel.digest(value)
            path = root/ref["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(value.encode())
        return compile_task(root,manifest)


class FrontierTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = environment(kernel.build(kernel.ROOT))
        cls.maximum = task()
        cls.minimum = task(minimize=True)

    def test_frame_and_conditional_rules(self):
        work = []
        prover = LocalSession(work=work)
        row = prover.check(self.maximum,self.env)
        self.assertEqual((row["proved"],row["pending"]),(21,0))
        self.assertEqual(row["family"],"open")
        self.assertEqual(row["coverage"],"open")
        self.assertEqual(row["frontier"]["status"],"conditional")
        self.assertEqual(len(row["frontier"]["axioms"]),15)
        self.assertIn("ORProof.Frontier.total",row["frontier"]["composition"])
        self.assertEqual(row["frontier"]["refinement"],"open")
        ids = set(self.maximum.index()["goal_refs"])
        for item in row["frontier"]["bindings"]:
            self.assertIn(item["obligation"], ids)
            self.assertIn(item["theorem"], row["frontier"]["axioms"])
        proc = self.maximum.revision.program.procedures[0]
        writes = program_graph(self.maximum)["sites"]["/body/1#frame"]["writes"]
        self.assertEqual(set(writes), {v for k,v in proc.blocks[0].args[0] if k!="bounded"})
        self.assertEqual(prover.check(self.maximum,self.env),row)
        self.assertEqual(len(work[-1]["reused"]),21)
        self.assertTrue(work[-1]["modules"])  # the rule audit still runs

    def test_bad_control_flow(self):
        for old, new, kind in (
            ("focus q at q - 1","focus q at q","live_region"),
            ("if q_prunable","if q_free == 0","no_improvement"),
            ("if q_empty","if q_free == 0","region_empty"),
            ("if q_free == 0","if 0 < q_free","singleton"),
            ("if q_bounded and q_closed","if 0 < q","global_closure"),
            ("decreases q_rank","decreases q","rank_decrease"),
            ("if q_bounded and q_left < 10","if q_left < 10","frontier_coverage"),
        ):
            with self.subTest(kind=kind):
                row = LocalSession().check(task(TEXT.replace(old,new)),self.env)
                self.assertEqual(row["status"],"open")
                self.assertIn(kind,[n["kind"] for n in row["goals"] if n["status"]=="open"])

    def test_missing_focus_and_explicit_values(self):
        for text in (TEXT.replace("    focus q at q - 1\n",""),
                     TEXT.replace("on q_first","on q_first values(1, 1)")):
            row = LocalSession().check(task(text),self.env)
            self.assertEqual(row["status"],"unsupported")
            self.assertFalse(row["goals"])

    def test_both_directions_and_changed_events(self):
        for current, counts in ((self.maximum, dict(split=24,prune=11,exclude=12,visit=2)),
                                (self.minimum, dict(split=6,prune=5,visit=2))):
            execution = run(current.revision.program,current.analysis,current.instance)
            result = box_trace.check(current,execution,1)
            self.assertEqual(result["counts"],counts)
            self.assertEqual(len(result["axioms"]),sum(counts.values()))
            self.assertEqual(result["family"],"open")
            bad = deepcopy(execution)
            bad["output"]["certificate"]["events"][0]["values"].pop()
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                box_trace.check(current,bad,1)

    def test_kernel_rejects_missing_values_and_false_lower_bound(self):
        c = self.minimum
        x = run(c.revision.program,c.analysis,c.instance)
        code, _, goals = box_trace.generate(c,x,1)
        for op,old,new in (("split","[0, 1]","[1, 1]"), ("prune","(2 : Int)","(99 : Int)")):
            goal = next(g for g in goals if g["op"]==op)
            self.assertIn(old,goal["statement"])
            code = code.replace(goal["statement"],goal["statement"].replace(old,new),1)
        status, _, log = kernel.check_module(kernel.ROOT,code,[g["theorem"] for g in goals])
        self.assertNotEqual(status,"accepted")
        self.assertGreaterEqual(log.count("error:"),2)

    def test_projection_is_checked_separately(self):
        c = compile_task(ROOT,load(ROOT/"examples/tasks/periods-bc.json"))
        x = run(c.revision.program,c.analysis,c.instance)
        x["projection"] = c.projection.validate(x)
        proof = box_trace.check(c,x,1)
        self.assertEqual(len(proof["goals"]),len(x["output"]["certificate"]["events"]))
        x["projection"]["common"] = 0
        with self.assertRaisesRegex(Diagnostic,"/projection"):
            box_trace.generate(c,x,1)
        del x["projection"]
        with self.assertRaisesRegex(Diagnostic,"/projection"):
            box_trace.generate(c,x,1)

    def test_incomplete_audit(self):
        with patch.object(kernel,"check_module",return_value=("accepted",{},"")):
            with self.assertRaisesRegex(Diagnostic,"E_KERNEL"):
                LocalSession().check(self.minimum,self.env)
