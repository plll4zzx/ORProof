"""Archive diagnostics. Synthetic transcripts never stand in for Lean audits."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tests.p7 import machine_review as review
from tests.p7 import machine_study as study
from tests.p7 import machine_trial as trial
from tests.p7.machine_controls import study_cases


class MachineReview(TestCase):
    def test_loop_ablation_preserves_initial_choice_and_ties(self):
        for name,raw,ref in study_cases():
            if name.startswith("assignment"):
                with self.assertRaisesRegex(ValueError,"exactly one"):
                    review.omit_loop(ref["source"])
            elif name.startswith("choose"):
                src = review.omit_loop(ref["source"])
                self.assertNotIn("while",src)
                run = trial.execute(raw,src)[-1]
                self.assertEqual(run["status"],"execution_checked")
                self.assertEqual(run["output"]["point"]["x"][0],1)
                after = trial.execute(raw,ref["source"])[-1]
                self.assertEqual(run["output"]["point"]==after["output"]["point"],name=="choose3")

    def test_disclosure_requires_matching_arm_and_no_hint(self):
        label,raw,ref = next(study_cases())
        c = study.packet({},raw,17,"C",ref)
        review.disclosure(c,"C",ref)
        with self.assertRaisesRegex(ValueError,"extra material"):
            review.disclosure(dict(c,given=ref),"C",ref)
        b = study.packet({},raw,17,"B",ref)
        with self.assertRaisesRegex(ValueError,"extra material"):
            review.disclosure(dict(b,given=ref),"B",ref)
        failure = dict(upper=2,first_failure="globalBound",status="open",
                       optimal=dict(missing=["globalBound"]))
        first = study.first_failure(label,ref,"algorithm")
        doc = study.packet({},raw,17,"minimal",first,report=dict(failure,lower=None))
        review.disclosure(doc,"minimal",first,failure)
        with self.assertRaisesRegex(ValueError,"starting point"):
            review.disclosure(dict(doc,initial=ref),"minimal",first,failure)
        doc["feedback"]["location"] = "globalBound"
        with self.assertRaisesRegex(ValueError,"feedback"):
            review.disclosure(doc,"minimal",first,failure)

    def test_digest_and_duplicate_keys(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"sample.json"
            p.write_bytes(b'{"arm":"C","arm":"A"}')
            with self.assertRaisesRegex(ValueError,"digest mismatch"):
                review.read(p,"a"*64)
            with self.assertRaises(ValueError):
                review.read(p)

    def test_index_generated_claims_and_events(self):
        for label,raw,ref in study_cases():
            run = trial.execute(raw,ref["source"])
            target = dict(model=review.packing.digest(raw),kind="optimal",
                          value=trial.po.number(run[-1]["exit"]["objective"]))
            nodes,missing,src,names,_ = trial.linked_module(raw,target,ref,run)
            self.assertFalse(missing)
            # Name coverage only. No kernel status is synthesized here.
            data = dict(goal=target,obligations=nodes,source=review.kernel.digest(src),
                        axioms=dict.fromkeys(names))
            receipt = review.evidence(data,run[-1],src)
            self.assertEqual(receipt["family"],"open")
            self.assertEqual(receipt["nodes"][-1]["name"],"certifiedResult")
            self.assertIn("SparseMachine.Linked",receipt["nodes"][-1]["claim"])
            self.assertEqual([e["taken"] for e in receipt["events"]],
                             [e["taken"] for e in run[-1]["trace"] if e["op"] in ("if","while")])
            altered = deepcopy(data)
            del altered["axioms"]["inputLink"]
            with self.assertRaisesRegex(ValueError,"unaudited"):
                review.evidence(altered,run[-1],src)
            with self.assertRaisesRegex(ValueError,"missing declaration"):
                review.evidence(data,run[-1],src.replace("theorem onlyRun ","theorem renamed "))
            broken = deepcopy(data)
            broken["obligations"][0]["depends"] = ["certifiedResult"]
            with self.assertRaisesRegex(ValueError,"dependency"):
                review.evidence(broken,run[-1],src)
