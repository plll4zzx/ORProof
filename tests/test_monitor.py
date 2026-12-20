"""Observable execution, mathematical result and requested contract stay distinct."""
from copy import deepcopy
from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from core.program import run
from formal import kernel
from frontends.task import compile_task, execute
from library import pack_trace
from tests.test_local_proofs import ROOT, example
from tests.test_knapsack_proof import pack, task


class MonitorTests(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        cls.manifest = example("pack-scan")
        cls.current = compile_task(ROOT, cls.manifest)
        c = cls.current
        cls.raw = (ROOT/c.sources["program"]["path"]).read_text(encoding="utf8")
        cls.runlog = run(c.revision.program, c.analysis, c.instance)

    def test_feasible_execution_and_refuted_contract_replay_together(self):
        row = execute(ROOT,self.manifest,[],trace=True)
        proof = row["proof"]
        self.assertEqual((proof["status"],proof["family"]), ("refuted","open"))
        self.assertEqual(proof["objective"], {"rat":[12,1]})
        self.assertEqual(proof["optimum"], {"rat":[15,1]})
        rec = proof["structured_trace"]
        self.assertEqual((rec["status"],rec["guarantee"],rec["event_count"]), ("proved","feasible",24))
        self.assertEqual(rec["source_binding"], "python")
        self.assertEqual((rec["interpreter_family"],rec["resource_cost"]), ("open","open"))
        self.assertEqual(set(rec["axioms"]), set(pack_trace.COMMON+pack_trace.SCAN))
        self.assertEqual(row,execute(ROOT,self.manifest,[],saved=row,cold=True))
        rec["guarantee"] = "optimal"
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            execute(ROOT,self.manifest,[],saved=row,cold=True)

    def test_nested_table_execution_links_source_full_log_and_optimum(self):
        row = execute(ROOT,example("pack-table"),[],trace=True)
        proof = row["proof"]
        rec = proof["structured_trace"]
        self.assertEqual(proof["status"], "proved")
        self.assertEqual((rec["guarantee"], rec["event_count"]), ("optimal",370))
        self.assertEqual(rec["source_binding"], "canonical_lean")
        self.assertEqual(rec["module"], kernel.digest(rec["target_source"]))
        self.assertEqual(rec["subject"], proof["subject"])
        self.assertEqual(rec["implementation"],row["execution"]["implementation"]["id"])
        self.assertEqual(set(rec["axioms"]), set(pack_trace.COMMON+pack_trace.tp.NAMES+pack_trace.tp.SOURCE_NAMES))
        self.assertNotIn("sorryAx",str(rec["axioms"]))

    def test_small_domains_and_negative_profit(self):
        for name in ("pack-table", "pack-scan"):
            base = compile_task(ROOT, example(name))
            text = (ROOT/base.sources["program"]["path"]).read_text(encoding="utf8")
            for obj in (pack([],[],0),pack([0,1],[-1,5],0)):
                current = replace(base,instance=obj,analysis=task(obj))
                log = run(current.revision.program,current.analysis,obj)
                checked = pack_trace.check(current,log,text)
                self.assertEqual(checked["event_count"],len(log["trace"]))
                self.assertEqual(checked["status"],"proved")

    def test_kernel_rejects_inconsistent_events_even_for_the_same_solution(self):
        for field in ("rank","branch","read","order","value","omission","answer"):
            with self.subTest(field=field):
                log = deepcopy(self.runlog)
                events = log["trace"]
                if field=="rank":
                    events[3]["rank"] -= 1
                elif field=="branch":
                    events[4]["taken"] = False
                elif field=="read":
                    events[4]["observations"][0][1] = 1
                elif field=="order":
                    events[5]["assignments"].reverse()
                elif field=="value":
                    events[5]["assignments"][1][2] += 1
                elif field=="omission":
                    events.pop(1)
                else:
                    log["output"]["point"]["x"] = [1,1,0,1,0]
                with self.assertRaisesRegex(Diagnostic, "E_KERNEL"):
                    pack_trace.check(self.current,log,self.raw)

    def test_each_profile_builds_every_direct_import(self):
        # A warm .lake directory can conceal missing build targets.
        for name in ("pack-table","pack-scan"):
            current = compile_task(ROOT,example(name))
            text = (ROOT/current.sources["program"]["path"]).read_text(encoding="utf8")
            execution = run(current.revision.program,current.analysis,current.instance)
            with patch.object(kernel,"lake") as lake, patch.object(kernel,"check_module") as check:
                lake.return_value.returncode = 0
                check.return_value = ("open",{}, "")
                with self.assertRaisesRegex(Diagnostic,"E_KERNEL"):
                    pack_trace.check(current,execution,text)
            imports = {line.split()[1] for line in check.call_args.args[1].splitlines()
                       if line.startswith("import ")}
            self.assertTrue(imports)
            self.assertEqual(lake.call_args.args[1],"build")
            self.assertEqual(imports,set(lake.call_args.args[2:]))

    def test_metadata_and_noncanonical_numbers_are_rejected_before_lean(self):
        for i,change in [(0,dict(procedure="Other")), (0,dict(depth=True)), (0,dict(block=False)),
                         (1,dict(op="let")), (1,dict(extra=True)), (3,dict(taken=1)),
                         (3,dict(rank=True)), (4,dict(observations=[["w",-1]])),
                         (5,dict(assignments=[["@0",0,True],["@2",None,2]]))]:
            log = deepcopy(self.runlog)
            log["trace"][i].update(change)
            with patch.object(kernel,"lake",side_effect=AssertionError), self.assertRaisesRegex(Diagnostic,"E_TRACE"):
                pack_trace.check(self.current,log,self.raw)
        for key in ("program","subject","implementation","instance","task"):
            with self.assertRaisesRegex(Diagnostic,"E_REFINEMENT"):
                pack_trace.check(self.current,dict(self.runlog,**{key:None}),self.raw)
        with self.assertRaisesRegex(Diagnostic,"E_REFINEMENT"):
            pack_trace.check(self.current,self.runlog,self.raw+"\n")

    def test_partial_audit_and_other_procedures_cannot_issue_a_receipt(self):
        with patch.object(kernel,"check_module",return_value=("accepted",{}, "")):
            with self.assertRaisesRegex(Diagnostic,"E_KERNEL"):
                pack_trace.check(self.current,self.runlog,self.raw)
        with self.assertRaisesRegex(Diagnostic,"E_REFINEMENT"):
            execute(ROOT,example("pack"),[],trace=True)
        with self.assertRaisesRegex(Diagnostic,"E_CAPABILITY"):
            execute(ROOT,self.manifest,[{}],trace=True)
