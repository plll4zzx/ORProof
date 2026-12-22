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
    result, texts = [], []
    for raw, edits in ((BOXES,search),(TABLE,table)):
        manifest = json.loads(raw)
        docs = {k:task.source(ROOT,k,r) for k,r in manifest["imports"].items()}
        docs["instance"] = json.dumps(dict(n=len(weights),capacity=capacity,w=weights,v=values))
        for old, new in edits:
            assert old in docs["program"]
            docs["program"] = docs["program"].replace(old,new)
        for k,v in docs.items():
            manifest["imports"][k]["sha256"] = kernel.digest(v)
        texts.append(docs["program"])
        result.append(task.compile_task(None,manifest,documents=docs))
    return (*result,texts[1],texts[0])


class ExactComparison(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT,"build","ORProof.Selection","ORProof.TableSource",
                    "ORProof.QueueSource","ORProof.FamilySource","ORProof.FamilyAudit",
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
                             "host_searchRaw","host_searchProgram","host_decisionMeaning","host_dataLink",
                             "host_searchFamily","host_sourceRun","ORProof.Queue.Exec.drive_iff",
                             "ORProof.Queue.Exec.clockResult","ORProof.Selection.executable",
                             "host_sourcePair","host_sourceResult","host_searchRecovery","host_tableRecovery",
                             "tableSource","Observed.checked","decisionPolicy","sharedModel","reported",
                             "ORProof.Monitor.balance","Observed.priced","host_tableFamilyWork",
                             "host_tableWorst","host_tableRunWork","host_tableTotals"):
                    self.assertIn(name,proof["axioms"])
                for role in ("search","table"):
                    x = tuple(report[role]["execution"]["output"]["point"]["x"])
                    self.assertEqual(rows[x],optimum)
                info = report["search"]["queue"]
                self.assertEqual(info["limit"],8*3**len(w)+5)
                self.assertEqual(info["left"],0)
                self.assertEqual(info["clock_remaining"],info["limit"]-info["steps"])
                self.assertEqual(info["frontier"],0)
                self.assertEqual(info["normalized_lower"],-optimum)
                self.assertEqual(proof["runtime_refinement"],"open")
                self.assertEqual(proof["bit_complexity"],"open")
                change = report["replacement"]
                edge = change["edge"]
                self.assertEqual(edge["change"],"replacement")
                self.assertEqual(edge["obligations"]["retained"],[])
                self.assertEqual(edge["local"]["reusable"],[])
                for role,side,action in [("search","before","retired"),("table","after","introduced")]:
                    index = report[role]["compiled"]
                    self.assertEqual(edge["obligations"][action],sorted(index["goal_refs"]))
                    run = change[side]
                    verification = run["verification"]
                    self.assertEqual(run["execution"]["total"],report[role]["execution"]["counts"])
                    self.assertEqual(verification["reused"],[])
                    self.assertEqual(verification["rechecked"],[g["site"] for g in run["local"]["goals"]])
                    self.assertCountEqual(verification["links"],index["goal_refs"])
                    self.assertCountEqual(verification["rechecked"],
                                          [s for sites in verification["links"].values() for s in sites])
                    attempts = verification["modules"]
                    self.assertEqual(verification["declaration_attempts"],sum(len(m["declarations"]) for m in attempts))
                    self.assertEqual(verification["rejected"],sum(m["status"]!="accepted" for m in attempts))
                recovery = change["joint"]["recovery"]
                self.assertIn("checkedRun",recovery["search_only"])
                self.assertIn("Observed.checked",recovery["table_only"])
                self.assertIn("ORProof.Selection.restore",recovery["shared"])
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

    def test_queue_syntax_and_control_edges(self):
        source = """program v1
algorithm Inspect() implements host
  frontier bag
  if bag_found or bag_closed and (bag - 1 + 2 <= 12) # inline
    focus bag at bag - (1 + 2)
    if bag_empty
      exclude bag
  else
    suspend bag
  finish bag
"""
        check = f"""import ORProof.QueueSource
import ORProof.Audit
open ORProof ORProof.Queue
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem layout : QueueSource.read {json.dumps(source)} = some [
  .start 1,
  .test (.either .found (.both .closed (.le (.add (.sub .count (.lit 1)) (.lit 2)) (.lit 12)))) 2 5,
  .focus (.sub .count (.add (.lit 1) (.lit 2))) 3,
  .test .empty 4 6, .exclude 6, .pause, .finish] := by rfl
run_cmd ORProof.audit `layout
"""
        names = ["layout"]
        for i,bad in enumerate((source+"  unknown bag\n", source.replace("bag_empty","bag"),
                                source.replace("suspend bag","suspend other"),
                                source.replace("  finish bag","  focus bag at 0"),
                                source.replace("  else","   else"))):
            name = f"reject{i}"
            names.append(name)
            check += f"theorem {name} : QueueSource.read {json.dumps(bad)} = none := by rfl\n"
            check += f"run_cmd ORProof.audit `{name}\n"
        status,_,log = kernel.audited_module(kernel.ROOT,check,names)
        self.assertEqual(status,"accepted",log)

    def test_reencoded_source_must_still_match_the_proof(self):
        a,b,src,raw = example([1],[2],1)
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            cli.prove(a,b,src,raw+"\n")
        code,names,_,_ = selection.generate(a,cli.observe(a),b,cli.observe(b),src,cli._model(a.instance),raw)
        # Change both the submitted definition and the host copy. Only the
        # semantic links can catch these, even if the old trace still works.
        docs = dict(a.documents)
        for before,after in [
            (raw,raw.replace("q_left < 10","q_left < 11")),
            (docs["problem"],docs["problem"].replace("maximize","minimize")),
            (docs["problem"],docs["problem"].replace("[0, 1]","[0, 2]")),
            (docs["instance"],docs["instance"].replace('"v": [2]','"v": [3]')),
            (docs["contract"],docs["contract"].replace("optimal","feasible")),
        ]:
            with self.subTest(after=after):
                self.assertNotEqual(before,after)
                edited = code.replace(json.dumps(before),json.dumps(after))
                self.assertNotEqual(edited,code)
                status,_,log = kernel.audited_module(kernel.ROOT,edited,names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error:",log)
                if before == docs["contract"]:
                    # Both elaborations must reject the unsupported guarantee
                    # before their error placeholders reach declaration checks.
                    self.assertEqual(log.count("error: invalid direct contract:"),2)
                    self.assertIn("expected direct decision contract",log)
                    self.assertIn("ORPROOF_FORBIDDEN sorryAx",log)
                else:
                    self.assertNotIn("ORPROOF_INPUT",log)
        renamed = code.replace("algorithm Boxes()", "algorithm Other()", 1)
        status,_,log = kernel.audited_module(kernel.ROOT,renamed,names)
        self.assertNotEqual(status,"accepted")
        self.assertIn("ORPROOF_INPUT searchText",log)

    def test_misreported_work(self):
        _,b,_,_ = example([0],[1],0)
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

    def test_wrong_pruning_with_and_without_a_visible_error(self):
        changes = (("q_prunable","q_prunable or q_found"),)
        args = example([1],[2],1,search=changes)
        self.assertEqual(cli.observe(args[0])["output"]["point"],cli.observe(args[1])["output"]["point"])
        with self.assertRaisesRegex(Diagnostic,"E_CAPABILITY"):
            cli.prove(*args)
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            cli.prove(*example([1,1],[1,2],1,search=changes))

    def test_recovery_must_not_use_the_other_algorithm(self):
        a,b,src,raw = example([1],[2],1)
        code,names,_,_ = selection.generate(a,cli.observe(a),b,cli.observe(b),src,cli._model(a.instance),raw)
        marker = "  obtain ⟨labels,ran⟩ := observedQueue"
        self.assertEqual(code.count(marker),1)
        crossed = code.replace(marker,"  obtain ⟨_,_,_,_,_,_⟩ := Observed.checked\n"+marker)
        status,_,log = kernel.audited_module(kernel.ROOT,crossed,names)
        self.assertEqual(status,"accepted",log)
        self.assertIn("Observed.checked",next(line for line in log.splitlines()
                      if line.startswith("ORPROOF_CLOSURE searchRecovery ")))
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            selection.recovery_dependencies(names,log)

    def test_equal_profit_does_not_authorize_a_different_recovered_point(self):
        a,b,src,raw = example([1,1],[1,1],1,search=(("q_first","q_last"),))
        left,right = cli.observe(a),cli.observe(b)
        self.assertEqual(left["output"]["point"]["x"],[0,1])
        self.assertEqual(right["output"]["point"]["x"],[1,0])
        code,names,_,_ = selection.generate(a,left,b,right,src,cli._model(a.instance),raw)
        # Swap answers in the generated goals AND the host copies, leaving
        # the actual trace and the optimal value unchanged.
        for old,new in [("[0, 1]","[1, 0]"),("[1, 0]","[0, 1]")]:
            with self.subTest(answer=old):
                edited = code.replace("Selection.decode "+old,"Selection.decode "+new)
                self.assertNotEqual(code,edited)
                status,_,log = kernel.audited_module(kernel.ROOT,edited,names)
                self.assertNotEqual(status,"accepted")
                self.assertIn("type mismatch",log)

    def test_cold_replacement_rechecks_every_local_claim(self):
        a,b,_,_ = example([2],[3],4)
        left,right = [(current,current.index(),cli.observe(current)) for current in (a,b)]
        version = kernel.build(kernel.ROOT)
        shared = cli.changes.replacement(left,right,version,cold=False)
        cold = cli.changes.replacement(left,right,version,cold=True)
        self.assertEqual(identity("replacement",shared),identity("replacement",cold))
        local = cold["after"]["local"]
        verification = cold["after"]["verification"]
        self.assertGreater(verification["rejected"],0)
        self.assertGreater(verification["declaration_attempts"],verification["distinct_accepted"])
        for fault in ("borrowed","reused","missing","failed","foreign"):
            with self.subTest(fault=fault):
                work = deepcopy(dict(verification,revision=b.id))
                proof = deepcopy(local)
                if fault == "borrowed":
                    proof["goals"][0]["obligation"] = left[1]["goal_refs"][0]
                elif fault == "reused":
                    work["reused"].append(work["rechecked"].pop())
                elif fault == "missing":
                    work["rechecked"].pop()
                elif fault == "failed":
                    for m in work["modules"]:
                        m["status"] = "open"
                else:
                    work["revision"] = a.id
                with self.assertRaisesRegex(Diagnostic,"E_COMPARISON"):
                    cli.changes.local_work(right[1],proof,work)

    def test_wrong_unreached_recurrence(self):
        args = ([2],[7],1)
        _,old,_,_ = example(*args)
        a,b,src,raw = example(*args,table=(("previous - w[i]","previous + stride - w[i]"),))
        self.assertEqual(cli.observe(old)["output"],cli.observe(b)["output"])
        with self.assertRaises(Diagnostic):
            cli.prove(a,b,src,raw)

    def test_false_flag_wrong_model_control_and_optimum(self):
        a,b,src,raw = example([1],[2],1)
        code,names,_,_ = selection.generate(a,cli.observe(a),b,cli.observe(b),src,cli._model(a.instance),raw)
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
        a,b,src,raw = example([1],[1],1)
        _,other,_,_ = example([1],[1],0)
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            cli.common(a,other)
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            cli.prove(a,b,src+"\n",raw)
        changed,_,_,changed_src = example([1],[1],1,search=(("q - 1","q - q"),))
        with self.assertRaisesRegex(Diagnostic,"E_CAPABILITY"):
            cli.prove(changed,b,src,changed_src)

    def test_replay_must_rebuild_even_with_a_fresh_digest(self):
        with patch.object(cli.scope_proof,"check_baseline"), patch.object(cli,"prove",return_value={"tested":True}):
            report,digest = cli.review(BOXES,TABLE,"local")
            for old in ("orproof.exact-comparison.v2","orproof.exact-comparison.v3","orproof.exact-comparison.v4"):
                legacy = dict(report,schema=old)
                with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                    cli.review(BOXES,TABLE,"local",saved=legacy,expected=identity(cli.SCHEMA,legacy))
            fake = dict(report,tested=False)
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                cli.review(BOXES,TABLE,"local",saved=fake,expected=identity(cli.SCHEMA,fake))
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                cli.review(BOXES+" ",TABLE,"local",saved=report,expected=digest)
