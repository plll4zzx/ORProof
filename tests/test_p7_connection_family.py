"""Generic scan proofs tied to the submitted program and the original two-vector contract."""
from copy import deepcopy
import json
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import family_graph as graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import PIN, ROOT

BASE = ROOT/"examples/p7/connection"
PROFILE = "ConnectionFamily.json"
APPROVED = "1f60f84ab3599388c351305e30ebb04bcc6bfde3c8532b7e6ea1bc5dd233fcd5"
PREVIOUS = "9ab89573c1114d1da990a50766a606e62d3428d250ebefd0570b8fd613fea92a"
NS = "ORProof.Connection."
ROOT_THEOREM = NS+"sourceOptimal"


def program(edit=None, data=None):
    manifest = load(BASE/"family-task.json")
    docs = {k: task.source(ROOT,k,v) for k,v in manifest["imports"].items()}
    if edit is not None:
        before, after = edit
        assert docs["program"].count(before) == 1
        docs["program"] = docs["program"].replace(before, after)
    if data is not None:
        docs["instance"] = json.dumps(data)
    for k in ("program","instance"):
        manifest["imports"][k]["sha256"] = kernel.digest(docs[k])
    return task.compile_task(None,manifest,documents=docs)


def execute(current, data=None):
    instance = current.instance if data is None else current.instance.problem.bind(data)
    return run(current.revision.program,current.analysis,instance)


class ConnectionFamily(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT,"build",*graph.MODULES).check_returncode()
        cls.bundle = graph.package(PROFILE,APPROVED)

    def audit(self,current,execution):
        graph.context(self.bundle[0],current.index())
        src = graph.generate(self.bundle,current,execution)
        names = self.bundle[0]["declarations"]
        status,axioms,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertEqual(set(axioms),set(names),log[-800:])
        return status,axioms,log

    def test_whole_family_uses_both_traversals_and_competes_against_vectors(self):
        raw = (BASE/"family-task.json").read_text(encoding="utf8")
        report,_ = family_evidence.review(raw,None,PIN,PROFILE,APPROVED,shared=6,array_facts=True)
        self.assertEqual(report["cold"],"identical_single_file")
        self.assertEqual(report["acceptance"],"open")
        proof = report["task"]["proof"]
        self.assertEqual((proof["status"],proof["family"],proof["local"]["proved"]),("proved","open",29))
        row, = report["revisions"]
        self.assertEqual(row["status"],"proved")
        self.assertEqual(row["optimality"]["scope"],"family")
        self.assertEqual(row["runtime_refinement"],"open")
        self.assertEqual(row["theorem"],ROOT_THEOREM)
        self.assertEqual(set(row["axioms"]),set(self.bundle[0]["declarations"]))
        self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in row["axioms"].values()))
        self.assertEqual({g["kind"] for g in row["goals"].values() if "family" in g},
                         {"termination","exit_coverage","feasibility","quality","budget"})
        budget, = (g["family"] for g in row["goals"].values() if g["kind"] == "budget" and "family" in g)
        self.assertEqual(budget,dict(theorem=NS+"contract",aspect="event_count_bounds"))
        charged = row["dependencies"][budget["theorem"]]
        for part in ("Sweep.events","Sweep.rectangle","Connection.buildTable","Connection.scan",
                     "Connection.recover","Segment.charged","Segment.append"):
            self.assertIn("ORProof."+part,charged)
        self.assertNotIn(NS+"checked",charged)
        deps = row["dependencies"][ROOT_THEOREM]
        for module,names in [
            ("Sweep","rectangle iterate orderedBranch assertion indexedWrite"),
            ("GridSearch","mark omitCell read initial keep improve"),
            ("PairChoice","singleton globalBound accept decline"),
            ("Connection","visit scanVisit replaceBest setPair recover startup"),
            ("Auto","complete returning")]:
            for name in names.split():
                self.assertIn("ORProof."+module+"."+name,deps)
        self.assertNotIn(NS+"checked",deps)
        self.assertNotIn(NS+"translation",deps)

    def test_competing_contract_cannot_relabel_the_theorem(self):
        single = task.compile_task(ROOT, load(BASE/"task.json"))
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            graph.context(self.bundle[0],single.index())
        index = deepcopy(program().index())
        index["direction"] = "minimize"
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            graph.context(self.bundle[0],index)
        with self.assertRaisesRegex(Diagnostic,"E_VERSION"):
            graph.package(PROFILE,"0"*64)
        with self.assertRaisesRegex(Diagnostic,"E_VERSION"):
            graph.package(PROFILE,PREVIOUS)

    def test_both_bounds_are_reachable_and_empty_rows_still_cost_steps(self):
        current = program()
        for n,m in [(0,0),(0,3),(3,0),(1,1),(2,3),(3,2)]:
            for allowed in (False,True):
                with self.subTest(n=n,m=m,allowed=allowed):
                    # With all transfers allowed, row-major rewards increase from 1 to n*m.
                    case = dict(n=n,m=m,finish=[0 if allowed else 1]*n,start=[0]*m,
                                inbound=[i*m for i in range(n)],outbound=list(range(1,m+1)))
                    sample = execute(current,case)
                    self.assertEqual(sample["status"],"execution_checked")
                    lo,hi = n*(8+6*m)+12,n*(8+11*m)+13
                    expected = hi if allowed and n*m else lo
                    self.assertEqual(len(sample["trace"]),expected)
                    self.assertEqual(sample["counts"]["steps"],expected)
                    self.assertEqual(sample["exit"]["objective"],n*m if allowed else 0)

    def test_one_missing_step_invalidates_only_the_cost_theorem(self):
        current = program()
        src = graph.generate(self.bundle,current,execute(current))
        # Tighten both the independent statement and the theorem. A mismatch of
        # signatures alone would not exercise the proof of the claimed bound.
        upper = "n*(8 + m*11) + 13"
        self.assertEqual(src.count(upper),2)
        src = src.replace(upper,"n*(8 + m*11) + 12")
        names = self.bundle[0]["declarations"]
        status,axs,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertNotEqual(status,"accepted")
        self.assertEqual(set(axs),set(names))
        self.assertEqual({k for k,v in axs.items() if "sorryAx" in v},{NS+"contract"})
        self.assertNotIn("ORPROOF_STATEMENT",log)

    def test_last_tie_replaces_first_without_changing_the_proof(self):
        tied = dict(n=2,m=1,finish=[0,0],start=[1],inbound=[1,1],outbound=[2])
        current = program(("gain < value","gain <= value"),tied)
        original = execute(program(),tied)
        modified = execute(current)
        self.assertEqual(list(original["output"]["point"]["x"]),[1,0])
        self.assertEqual(list(modified["output"]["point"]["x"]),[0,1])
        self.assertEqual(original["exit"]["objective"],modified["exit"]["objective"])
        status,_,log = self.audit(current,modified)
        self.assertEqual(status,"accepted",log[-800:])
        self.assertIn("ORProof.Sweep.orderedBranch",graph.dependencies(self.bundle[0],log)[ROOT_THEOREM])

    def test_same_sample_cannot_mask_lost_profit_bad_rank_or_bad_write(self):
        narrow = dict(n=1,m=1,finish=[0],start=[0],inbound=[0],outbound=[1])
        wide = dict(n=1,m=3,finish=[0],start=[0,1,2],inbound=[1],outbound=[0,0,0])
        for edit,site,case,code in [
            (("gain < value","gain + 1 < value"),"comparePair",narrow,None),
            (("decreases m - b","decreases 2 - b"),"scanVisit",wide,"E_RANK"),
            (("second[right]","second[1]"),"setPair",narrow,"E_INDEX")]:
            with self.subTest(site=site):
                current = program(edit)
                sample = execute(current)
                self.assertEqual(sample["status"],"execution_checked")
                self.assertEqual(sample["exit"]["objective"],14)
                other = execute(current,case)
                if code:
                    self.assertEqual(other["status"],"execution_error")
                    self.assertEqual(other["diagnostic"]["code"],code)
                else:
                    self.assertEqual(other["status"],"counterexample")
                status,axs,_ = self.audit(current,sample)
                self.assertNotEqual(status,"accepted")
                for name in (NS+site,ROOT_THEOREM):
                    self.assertIn("sorryAx",axs[name])
                for name in (NS+"translation",NS+"checked"):
                    self.assertNotIn("sorryAx",axs[name])

    def test_lost_transfer_fails_the_table_before_the_second_pass(self):
        current = program(("finish[i] <= start[j]","finish[i] < start[j]"))
        sample = execute(current)
        self.assertEqual(sample["status"],"counterexample")
        status,axs,_ = self.audit(current,sample)
        self.assertNotEqual(status,"accepted")
        for name in ("visit","buildTable","sourceOptimal"):
            self.assertIn("sorryAx",axs[NS+name])
        self.assertNotIn("sorryAx",axs[NS+"scan"])

    def test_renamed_program_and_more_than_256_binary_assignments(self):
        # Directly check the family, translation and trace. The finite instance
        # proof in task.execute has a separate 256-assignment budget.
        data = dict(n=3,m=6,finish=[6,4,7],start=[0,1,2,3,4,7],
                    inbound=[-8,1,15],outbound=[100,90,80,70,-1,3])
        current = program(("Connection()","PairSelection()"),data)
        sample = execute(current)
        self.assertEqual(sample["status"],"execution_checked")
        self.assertEqual(sample["exit"]["objective"],18)
        status,_,log = self.audit(current,sample)
        self.assertEqual(status,"accepted",log[-800:])
        self.assertIn(ROOT_THEOREM,graph.dependencies(self.bundle[0],log))
