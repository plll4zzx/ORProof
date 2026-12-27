"""Check exact branch and loop indexing, including omitted and dead sites."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from tests.p7 import machine_study as study, machine_trial as trial
from tests.p7.machine_controls import public_cases, study_cases


def trace_repairs(out):
    """Developer interventions only. A fixed execution repair and its failed parents."""
    label,raw,ref = next((t for t in study_cases() if t[0]=="choose2"))
    source = ref["source"]
    changes = [("bad_invariant",source.replace("i <= n","i < n")),
               ("nondecreasing",source.replace("n - i","n")),
               ("negative_exit",source.replace("n - i","n - i - 1")),
               ("corrected",source)]
    out.mkdir(parents=True,exist_ok=False)
    parent = None
    for tag,text in changes:
        path = out/tag
        proposal = dict(ref,source=text)
        r = trial.audit(raw,proposal,path/"initial",parent=parent)
        trial.cold(path/"initial",path/"cold",r["request"])
        parent = r["request"]
        feedback = {arm:study.project(r,arm) for arm in study.CONDITIONS}
        trial.write(path/"feedback.json",trial.encoded(feedback))
        yield tag,r,feedback


class ControlTrace(TestCase):
    def test_distinguish_exit_failure_and_rank_then_replay(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/"repairs"
            results = list(trace_repairs(out))
            expected = [("E_INVARIANT","/body/3/2/0","invariant_true",False),
                        ("E_RANK","/body/3/3","rank_nonnegative_and_decreasing",3),
                        ("E_RANK","/body/3/3","rank_nonnegative_and_decreasing",-1)]
            parent = None
            for (tag,r,fb),(code,site,condition,value) in zip(results[:-1],expected,strict=True):
                self.assertEqual((r["parent"],r["lower"],r["upper"]),(parent,None,None))
                self.assertEqual(r["status"],"execution_open")
                self.assertEqual(fb["fixed"],fb["minimal"])
                self.assertEqual(fb["minimal"],dict(passed=False,lower=None,upper=None))
                self.assertEqual(fb["detailed"]["location"],site)
                data = fb["detailed"]["condition"]
                self.assertEqual((data["code"],data["required"],data["actual"]),(code,condition,value))
                self.assertNotIn("source",data)
                parent = r["request"]
            tag,r,_ = results[-1]
            self.assertEqual((r["parent"],r["lower"],r["upper"]),(parent,1,1))
            self.assertIn("controlCovered",r["optimal"]["axioms"])
            self.assertEqual(r["family"],"open")
            p = out/tag/"initial"
            controls = json.loads((p/"controls.json").read_bytes())
            self.assertEqual([(e["taken"],e["rank"]) for e in controls["visits"] if e["rank"] is not None],
                             [(True,2),(True,1),(False,0)])
            self.assertEqual(controls["revision"],r["request"])
            (p/"controls.json").write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError,"different replay"):
                trial.cold(p,out/"tamper",r["request"])

    def test_static_catalog_includes_unvisited_branch(self):
        _,raw,ref = next(public_cases())
        src = ref["source"].replace("while i < n","while i < 1")
        _,_,program,_,r = trial.execute(raw,src)
        ctl = trial.trace_goals.outline(program,r)
        self.assertEqual([s["operation"] for s in ctl["sites"]],["while","if"])
        self.assertEqual([(v["pc"],v["taken"]) for v in ctl["visits"]],[(3,False)])

    def test_kernel_rejects_omissions_and_forged_visits(self):
        _,raw,ref = next(public_cases())
        trial.build()
        run = trial.execute(raw,ref["source"])
        goal = dict(kind="optimal",model=trial.packing.digest(raw),value=2)
        _,_,src,names,_ = trial.linked_module(raw,goal,ref,run)
        original = trial.trace_goals.outline(run[2],run[-1])
        examples = []
        for change in ("site","guard","skip_exit","target","rank","position","invariants"):
            data = deepcopy(original)
            if change=="site":
                data["sites"].pop()
            elif change=="guard":
                data["visits"][1]["taken"] = False
            elif change=="skip_exit":
                data["visits"].pop()
            elif change=="target":
                data["visits"][1]["target"] += 1
            elif change=="rank":
                data["visits"][-1]["rank"] += 1
            elif change=="position":
                data["visits"][0]["index"] += 1
            else:
                data["sites"][0]["invariants"] = []
            body = trial.trace_goals.declarations(data)
            sites,visits = [line.split(" := ",1)[1] for line in body.splitlines() if line.startswith("def ")]
            if change in ("site","invariants"):
                claim = "ORProof.SparseControl.sites sourceMachine ≠ "+sites
                known = "controlCatalog"
            else:
                claim = "ORProof.SparseControl.inspect sourceMachine observed ≠ some "+visits
                known = "checkedVisits"
            # Reuse the checked equality. Do not ask Lean's diagnostic printer
            # to normalize the entire program for each failing equality.
            name = "reject_"+change
            names.append(name)
            examples.append(f"theorem {name} : {claim} := by\n  rw [{known}]\n  decide +kernel\n"
                            f"run_cmd ORProof.audit `{name}")
        status,axioms,log = kernel.audited_module(kernel.ROOT,src+"\n".join(examples)+"\n",names)
        self.assertEqual(status,"accepted",log[-900:])
        self.assertTrue(kernel.valid_audit(names,axioms))
        self.assertEqual(sum(n.startswith("reject_") for n in axioms),7)
