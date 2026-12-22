"""Compare all-action stack proofs with a separately counted bit-set enumeration."""
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import explore, run
from formal import family_graph, kernel
from frontends import family_evidence, task
from tests.cover_oracle import graphs, matching
from tests.p7.unweighted import D, PIN, ROOT, bits, inputs

PROFILE = "CoverBudget.json"
APPROVED = "8ad347a88b7fff7138485ed7acc8455770c7085e1a3a64c7c62d8cfee7079465"
OLD = "6528e26fad4ea47c992fa799300146b6e04d6d5e70af68fbdf505bdb8f4d7128"
NS = "ORProof.CoverStack."
COST = NS+"contract"


def recount(n, edges, path, price):
    """Replay only on bit masks. Bill a visit even for the final empty menu."""
    m = len(edges)
    masks = [(1 << i) | (1 << j) for i,j in edges]
    used = 0
    steps,reads,writes,comparisons,updates = 2,1,n+1,0,0
    for action in (*path,None):
        steps += 1
        reads += (n+2) + (n+2) + (1+4*m)
        comparisons += 2 + max(m-1,0)
        allowed = [i for i,mask in enumerate(masks) if not mask & used]
        if action is None:
            if allowed:
                raise AssertionError("early return")
            steps += 1
            reads += 1
            break
        if action not in allowed:
            raise AssertionError("illegal continuation")
        steps += 2
        reads += 1+6*m+len(allowed)*price[0]+4
        comparisons += m+len(allowed)*price[1]+len(allowed)-1
        writes += 3
        updates += 2
        used |= masks[action]
    return dict(steps=steps,reads=reads,writes=writes,comparisons=comparisons,vector_updates=updates)


class CoverBudget(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = task.compile_task(ROOT,load(D/"task.json"))
        cls.variants = [cls.base]
        for change in load(D/"reprice.json"):
            cls.variants.append(cls.variants[-1].revise(change))
        cls.degree = cls.base.revise(load(D/"degree.json")[0])
        cls.bundle = family_graph.package(PROFILE,APPROVED)
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT,"build",*family_graph.MODULES,*cls.bundle[0]["modules"]).check_returncode()

    def test_every_walk_against_independent_legal_sets_and_charges(self):
        total = 0
        for n,edges in graphs(4):
            m = len(edges)
            case = self.base.instance.problem.bind(inputs(n,edges))
            expected = sorted(matching(edges))
            prices = [(1,0),(1,0),(4,0),(1+28*m,9*m),(1+24*m,8*m)]
            for cur,price in zip([*self.variants,self.degree],prices,strict=True):
                tree = explore(cur.revision.program,cur.analysis,case)
                self.assertEqual((tree["status"],tree["coverage"]),("instance_checked","complete"))
                actual = []
                for e in tree["executions"]:
                    path = tuple(e["actions"])
                    actual.append((path,bits(e["exit"]["point"])))
                    counts = recount(n,edges,path,price)
                    self.assertEqual({k:e["counts"][k] for k in counts},counts,(n,edges,path,price))
                    self.assertEqual(len(e["trace"]),counts["steps"])
                    total += 1
                self.assertEqual(sorted(actual),expected)
        self.assertEqual(total,1050)

    def test_cheaper_score_can_choose_more_vertices_and_read_more_overall(self):
        # Same proof bundle. A static degree sum ignores which edges disappeared.
        edges = [(0,4),(0,5),(1,3),(1,4),(2,3),(2,5)]
        instance = self.base.instance.problem.bind(inputs(6,edges))
        for cur,path,value,reads,comparisons in [
            (self.degree,[0,2,5],6,1739,533),
            (self.variants[-1],[0,4],4,1728,526)]:
            e = run(cur.revision.program,cur.analysis,instance)
            self.assertEqual(e["status"],"execution_checked")
            self.assertEqual((e["actions"],e["exit"]["objective"]),(path,value))
            self.assertEqual((e["counts"]["reads"],e["counts"]["comparisons"]),(reads,comparisons))
        # The original task's instance remains bound to the submitted revision.
        cur = self.degree
        family_graph.context(self.bundle[0],cur.index())
        source = family_graph.generate(self.bundle,cur,run(cur.revision.program,cur.analysis,cur.instance))
        status,axs,log = kernel.audited_module(kernel.ROOT,source,self.bundle[0]["declarations"])
        self.assertEqual(status,"accepted",log[-600:])
        self.assertTrue(all(set(v) <= kernel.APPROVED_AXIOMS for v in axs.values()))
        deps = family_graph.dependencies(self.bundle[0],log)
        self.assertIn(NS+"scoreForecast",deps[COST])
        self.assertIn("ORProof.AllActions.ratedSum",deps[COST])
        self.assertNotIn(NS+"membership",deps[COST])
        self.assertIn("Matching.allChoices",deps[NS+"sourceRatio"])

    def test_same_graph_same_score_different_bills(self):
        cur = self.base
        selected = run(cur.revision.program,cur.analysis,cur.instance)
        tree = explore(cur.revision.program,cur.analysis,cur.instance)
        self.assertEqual(selected["actions"],[0,2])
        self.assertEqual({tuple(e["actions"]):tuple(e["counts"][key] for key in
                          ("steps","reads","writes","comparisons","vector_updates"))
                          for e in tree["executions"]},
                         {(0,2):(10,127,11,20,4),(1,):(7,78,8,13,2),(2,0):(10,127,11,20,4)})

    def test_equal_lengths_can_hide_an_extra_candidate(self):
        # A path of four edges can leave one or two eligible edges after round one.
        case = self.base.instance.problem.bind(inputs(5,[(0,1),(1,2),(2,3),(3,4)]))
        for cur,delta in zip(self.variants,[(1,1),(1,1),(4,1),(113,37)],strict=True):
            tree = explore(cur.revision.program,cur.analysis,case)
            self.assertEqual(tree["coverage"],"complete")
            counts = {tuple(e["actions"]):e["counts"] for e in tree["executions"]}
            self.assertEqual(set(counts),{(0,2),(0,3),(1,3),(2,0),(3,0),(3,1)})
            self.assertEqual({c["steps"] for c in counts.values()},{10})
            self.assertEqual(tuple(counts[0,2][k]-counts[1,3][k] for k in ("reads","comparisons")),delta)

    def test_repriced_roots_link_actual_walk_cost_and_original_ratio(self):
        report,_ = family_evidence.review((D/"task.json").read_text(encoding="utf8"),
                     (D/"reprice.json").read_text(encoding="utf8"),PIN,PROFILE,APPROVED,shared=16)
        self.assertEqual(report["cold"],"identical_single_file")
        self.assertEqual(report["acceptance"],"open")
        self.assertEqual(len(report["revisions"]),4)
        for i,(row,reuse) in enumerate(zip(report["revisions"],report["reuse"],strict=True)):
            self.assertEqual(row["status"],"proved")
            self.assertEqual((row["family_paths"],row["execution_scope"]),("all","preferred_path"))
            self.assertEqual(row["runtime_refinement"],"open")
            roots = {g["kind"]:g["family"] for g in row["goals"].values() if "family" in g}
            self.assertEqual(roots["budget"],dict(theorem=COST,aspect="event_count_exact"))
            self.assertEqual(roots["quality"]["theorem"],NS+"sourceRatio")
            closure = set(row["dependencies"][COST])
            for step in ("Meter.expression","Meter.choices","Meter.loop","Meter.ratedPeak","Meter.select",
                         "Meter.finish","CoverStack.walkCost","CoverStack.paidWrite","CoverStack.scoreForecast",
                         "CoverStack.layout","CoverStack.measuredCover"):
                self.assertIn("ORProof."+step,closure)
            self.assertNotIn(NS+"checked",closure)
            self.assertNotIn(NS+"translation",closure)
            self.assertEqual("ORProof.CoverStack.membership" in closure,i==3)
            if i:
                self.assertIn(COST,reuse["declarations"]["rechecked"])
                self.assertIn("ORProof.Meter.select",reuse["theorems"][COST]["reused"])

    def test_price_or_account_error_cannot_be_hidden_by_the_ratio(self):
        cur = self.base
        src = family_graph.generate(self.bundle,cur,run(cur.revision.program,cur.analysis,cur.instance))
        names = self.bundle[0]["declarations"]
        for before,after,hits,failed in [
            ("+q*br","+k*br",2,{COST}),
            ("| .load _ => some (1,0)","| .load _ => some (0,0)",1,{NS+"scoreForecast",COST})]:
            with self.subTest(change=after):
                self.assertEqual(src.count(before),hits)
                status,axs,log = kernel.audited_module(kernel.ROOT,src.replace(before,after),names)
                self.assertNotEqual(status,"accepted")
                self.assertEqual(set(axs),set(names),log[-500:])
                self.assertEqual({k for k,v in axs.items() if "sorryAx" in v},failed)
                self.assertNotIn("ORPROOF_STATEMENT",log)

    def test_removed_action_loses_closure_and_cost_even_with_unchanged_sample(self):
        cur = self.base.revise(load(D/"remove.json")[0])
        sample = run(cur.revision.program,cur.analysis,cur.instance)
        self.assertEqual(sample["status"],"execution_checked")
        src = family_graph.generate(self.bundle,cur,sample)
        names = self.bundle[0]["declarations"]
        status,axs,log = kernel.audited_module(kernel.ROOT,src,names)
        self.assertNotEqual(status,"accepted")
        self.assertEqual(set(axs),set(names),log[-500:])
        self.assertEqual({k for k,v in axs.items() if "sorryAx" in v},
                         {NS+"layout",NS+"sourceRatio",COST})
        with self.assertRaisesRegex(Diagnostic,"E_VERSION"):
            family_graph.package(PROFILE,OLD)
