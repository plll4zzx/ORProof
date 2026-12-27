"""Test original-row diagnostics, projections and a decision-order ablation."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import machine_capacity as exp, machine_review as review
from tests.p7 import machine_study as study, machine_trial as trial, machine_violation as diag


class Violations(TestCase):
    def test_bad_witness_transcripts(self):
        line = diag.MARK+'{"index":1,"name":"pick","side":"E-","residual":1}'
        self.assertEqual(diag.witness(line)["name"],"pick")
        for value in ["",line+"\n"+line,line.replace('1','true'),line.replace('E-','cost'),
                      line.replace('"residual":1','"residual":0'),line.replace('{','{"name":"x",'),
                      line.replace('{','{"source":"old",')]:
            with self.subTest(value=value), self.assertRaises(ValueError):
                diag.witness(value)

    def test_accepted_projection_and_redaction(self):
        _,raw,proposal = next(exp.faults())
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            r = trial.audit(raw,proposal,folder/"initial")
            trial.cold(folder/"initial",folder/"cold",r["request"])
            expected = dict(index=0,name="pick",side="E+",residual=2)
            meta = dict(arm="counterexample",request=r["request"])
            checked = review.control(folder,meta,raw,proposal)
            self.assertEqual(checked["violation"]["witness"],expected)
            public = dict(passed=False,lower=None,upper=None)
            self.assertEqual(study.project(r,"fixed"),public)
            self.assertEqual(study.project(r,"minimal"),public)
            self.assertEqual(study.project(r,"detailed"),
                             dict(public,status="execution_open",location="execution",
                                  missing=[],violation=expected))
            stale = deepcopy(r)
            stale["violation"]["status"] = "lean_error"
            self.assertNotIn("violation",study.project(stale,"detailed"))
            bad = folder/"cold"/"violation"/"audit.log"
            bad.write_text(bad.read_text(encoding="utf8").replace('"pick"','"other"'),encoding="utf8")
            with self.assertRaisesRegex(ValueError,"different violation"):
                review.control(folder,meta,raw,proposal)
            for tag in ("initial","cold"):
                file = folder/tag/"report.json"
                report = review.read(file)
                report["violation"]["witness"]["residual"] = 7
                file.write_bytes(trial.encoded(report))
            with self.assertRaisesRegex(ValueError,"different violation"):
                review.control(folder,meta,raw,proposal)

    def test_kernel_binds_row_name_side_value_and_index(self):
        _,raw,proposal = next(exp.faults())
        trial.build()
        run = trial.execute(raw,proposal["source"])
        _,_,code,names,_ = trial.violation_module(raw,run)
        edits = {"index":"index := 1","name":'name := "elsewhere"',"side":'side := "E-"',
                 "residual":"residual := 1","absent":"index := 99"}
        for tag,edit in edits.items():
            name = "reject_"+tag
            names.append(name)
            code += (f"theorem {name} : ORProof.SparseViolation.check bytesIn inputModel [1,1,1] "
                     f"{{offending with {edit}}} = false := by decide +kernel\n"
                     f"run_cmd ORProof.audit `{name}\n")
        names.append("reject_different_point")
        code += ("theorem reject_different_point : ORProof.SparseViolation.check bytesIn inputModel "
                 "[0,0,1] offending = false := by decide +kernel\n"
                 "run_cmd ORProof.audit `reject_different_point\n")
        status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
        self.assertEqual(status,"accepted",log[-1200:])
        self.assertTrue(kernel.valid_audit(names,axioms))
        self.assertEqual(sum(n.startswith("reject_") for n in axioms),6)

    def test_feasible_run_has_no_conflict_path(self):
        for label,model,ref,_ in exp.machine_rows.cases():
            with self.subTest(label=label):
                run = trial.execute(model,exp.SCAN)
                self.assertEqual(run[-1]["status"],"execution_checked")
                with self.assertRaisesRegex(ValueError,"failed point"):
                    trial.violation_module(model,run)
        pairs = []
        for label,raw,ref in exp.stress():
            pairs.append([trial.execute(raw,src)[-1]["exit"]["objective"]
                          for src in (ref["source"],exp.REVERSE)])
        self.assertEqual(pairs,[[6,3],[3,6]])
