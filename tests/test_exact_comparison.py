"""Check all-input claims, their connection to submitted code, and both concrete traces."""
from collections import Counter
from copy import deepcopy
from itertools import product
from unittest import TestCase
from unittest.mock import patch

import json
from pathlib import Path
from core.math import Diagnostic, identity
from frontends import exact_comparison as cli, task
from formal import kernel, selection, table_work

ROOT = kernel.ROOT.parent
BOXES, TABLE = [(ROOT/f"examples/tasks/pack-{name}.json").read_text(encoding="utf8")
                for name in ("boxes","table")]


def example(weights, values, capacity, *, search=(), table=()):
    result = []
    for raw, edits in ((BOXES,search),(TABLE,table)):
        manifest = json.loads(raw)
        docs = {k:task.source(ROOT,k,r) for k,r in manifest["imports"].items()}
        docs["instance"] = json.dumps(dict(n=len(weights),capacity=capacity,w=weights,v=values))
        for old, new in edits:
            assert old in docs["program"]
            docs["program"] = docs["program"].replace(old,new)
        for k,v in docs.items():
            manifest["imports"][k]["sha256"] = kernel.digest(v)
        result.append(task.compile_task(None,manifest,documents=docs))
    return (*result,docs["program"])


class ExactComparison(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT,"build","ORProof.Selection","ORProof.TableSource",
                    "ORProof.TableWork","ORProof.QueueWork","ORProof.Audit","ORProof.Expected").check_returncode()

    def test_empty_signed_zero_weight_and_ties(self):
        for w,v,c,edits in [
            ([],[],0,()),
            ([0,0,0],[1,2,3],2,()),
            ([3,4],[7,8],2,()),
            ([0,1,0],[-1,8,3],0,(("q - 1","0"),("q_left < 10","q_left < 0"))),
            ([1,1],[1,1],1,(("q_first","q_last"),)),
            ([2,3,1],[3,4,-5],4,(("q - 1","0"),("q_first","q_last"))),
        ]:
            with self.subTest(w=w,v=v,c=c):
                report = cli.prove(*example(w,v,c,search=edits))
                rows = {x:sum(a*b for a,b in zip(x,v)) for x in product(range(2),repeat=len(w))
                        if sum(a*b for a,b in zip(x,w)) <= c}
                optimum = max(rows.values())
                proof = report["proof"]
                self.assertEqual(proof["optimum"],optimum)
                for name in ("ORProof.Selection.forward","ORProof.Selection.backward",
                             "ORProof.Selection.observed","host_allInputs","host_allBoxes","host_compared",
                             "tableSource","Observed.checked","decisionPolicy","sharedModel","reported",
                             "ORProof.Monitor.balance","Observed.priced","host_tableFamilyWork",
                             "host_tableWorst","host_tableRunWork","host_tableTotals"):
                    self.assertIn(name,proof["axioms"])
                for role in ("search","table"):
                    x = tuple(report[role]["execution"]["output"]["point"]["x"])
                    self.assertEqual(rows[x],optimum)
                info = report["search"]["queue"]
                self.assertEqual(info["limit"],8*3**len(w)+5)
                self.assertEqual(info["frontier"],0)
                self.assertEqual(info["normalized_lower"],-optimum)
                self.assertEqual(proof["runtime_refinement"],"open")
                self.assertEqual(proof["bit_complexity"],"open")
                work = report["table"]["work"]
                e = report["table"]["execution"]
                pc = Counter(r["block"] for r in e["trace"])
                fits = sum(wi <= j for wi in w for j in range(c+1))
                picks = e["output"]["point"]["x"].count(1)
                self.assertEqual(work["fit_updates"],fits)
                self.assertEqual(work["selected"],picks)
                self.assertEqual(work["vector_updates"],pc[12]+pc[22])
                self.assertEqual(work["steps"],len(e["trace"]))
                self.assertEqual(work["steps"] == work["bound"],all(not wi for wi in w) and picks == len(w))
                for phase,lo,hi in (("preprocess",0,4),("compute",4,14),("postprocess",14,24),("verify",24,28)):
                    self.assertEqual(work["phases"][phase],sum(pc[j] for j in range(lo,hi)))
                if w == [1,1]:
                    self.assertFalse(cli.summarize(report)["same_point"])

    def test_misreported_work(self):
        _,b,_ = example([0],[1],0)
        row = cli.observe(b)
        data = cli._model(b.instance)
        table_work.summary(data,row)
        for field in ("steps","writes","iterations","phases","trace"):
            with self.subTest(field=field), self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                fake = deepcopy(row)
                if field == "steps":
                    fake["counts"]["steps"] += 1
                elif field == "writes":
                    fake["counts"]["vector_updates"] -= 1
                elif field == "iterations":
                    fake["cost"]["loop_iterations"][0]["iterations"] = True
                elif field == "phases":
                    fake["cost"]["phases"]["postprocess"]["steps"] -= 1
                    fake["cost"]["phases"]["compute"]["steps"] += 1
                else:
                    fake["trace"].pop()
                table_work.summary(data,fake)

    def test_wrong_unreached_recurrence(self):
        args = ([2],[7],1)
        _,old,_ = example(*args)
        a,b,src = example(*args,table=(("previous - w[i]","previous + stride - w[i]"),))
        self.assertEqual(cli.observe(old)["output"],cli.observe(b)["output"])
        with self.assertRaises(Diagnostic):
            cli.prove(a,b,src)

    def test_false_flag_wrong_model_control_and_optimum(self):
        a,b,src = example([1],[2],1)
        code,names,_,_ = selection.generate(a,cli.observe(a),b,cli.observe(b),src,cli._model(a.instance))
        start = code.index("theorem tableSource :")
        end = code.index("theorem sharedModel",start)
        weaker = code[:start]+"theorem tableSource : True := by trivial\n"+code[end:]
        status,_,log = kernel.audited_module(kernel.ROOT,weaker,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("ORPROOF_STATEMENT tableSource",log)
        for old,new in [
            ("(.both (.lt (.lit 0) (.lit 0)) .closed)","(.both .bounded .closed)"),
            (".test .empty 8 9",".test .empty 10 9"),
            ("Selection.model 1 1 Observed.weights","Selection.model 1 0 Observed.weights"),
            ("target.best = some ([1], -(2 : Int))","target.best = some ([1], -(3 : Int))"),
            ("theorem allInputs :","theorem allInputs : False ∧"),
            ("TableWork.spanCost 14 24 Observed.events.reverse = 11",
             "TableWork.spanCost 14 24 Observed.events.reverse = 10"),
            ("[22, 6, s.k,","[21, 6, s.k,"),
            ("log.length = TableWork.bound n W","log.length < TableWork.bound n W"),
        ]:
            with self.subTest(new=new):
                self.assertIn(old,code)
                status,_,_ = kernel.audited_module(kernel.ROOT,code.replace(old,new,1),names)
                self.assertNotEqual(status,"accepted")

    def test_different_task_source_and_unmatched_strategy(self):
        a,b,src = example([1],[1],1)
        _,other,_ = example([1],[1],0)
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            cli.common(a,other)
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            cli.prove(a,b,src+"\n")
        changed,_,_ = example([1],[1],1,search=(("q - 1","q - q"),))
        with self.assertRaisesRegex(Diagnostic,"E_CAPABILITY"):
            cli.prove(changed,b,src)

    def test_replay_must_rebuild_even_with_a_fresh_digest(self):
        with patch.object(cli.scope_proof,"check_baseline"), patch.object(cli,"prove",return_value={"tested":True}):
            report,digest = cli.review(BOXES,TABLE,"local")
            fake = dict(report,tested=False)
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                cli.review(BOXES,TABLE,"local",saved=fake,expected=identity(cli.SCHEMA,fake))
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                cli.review(BOXES+" ",TABLE,"local",saved=report,expected=digest)
