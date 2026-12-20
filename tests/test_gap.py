"""One immutable ratio objective, independent program and proof routes."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from unittest import TestCase

from core.math import Diagnostic, load
from core.synthesis.gap import Study, residual, search
from formal import kernel
from formal.gap import _module, prove


ROOT = Path(__file__).resolve().parents[1]/"examples/gap"
CAP = load(ROOT/"capacity.json")
COVER = load(ROOT/"cover.json")


def node(report, name):
    return report["graph"]["nodes"]["apply/"+name]


class RatioSearch(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = prove(CAP)
        cls.cover = prove(COVER)

    def test_three_independent_improvements(self):
        r = self.result
        self.assertEqual(r["baseline"],dict(upper=120,lower=50,gap={"rat":[20,1]},sufficient=False,
                                           fixed_lower_max_cost=100,fixed_upper_min_bound=60))
        self.assertEqual(r["status"],"proved")
        self.assertIn("selectedRatio",r["proof"]["axioms"])
        for deps in r["proof"]["axioms"].values():
            self.assertLessEqual(set(deps),{"propext","Classical.choice","Quot.sound"})
        expected = [(120,50,False),(100,50,True),(120,55,False),(120,60,True),(110,55,True),(120,60,True)]
        self.assertEqual(len(r["routes"]),len(expected))
        for route,(u,l,ok) in zip(r["routes"],expected):
            pair = route["comparison"]
            self.assertEqual((pair["upper"],pair["lower"],pair["sufficient"]),(u,l,ok))
            detail = r["proof"]["comparisons"][route["name"]]
            self.assertEqual(detail["claim"],"ratio" if ok else "insufficient_pair")
            self.assertIn(detail["targets"],r["proof"]["axioms"])
        self.assertEqual(r["work"]["box_points"],75)
        self.assertEqual(r["work"]["rule_attempts"],13)
        self.assertEqual(r["routes"][-1]["saved_cost"],0)
        self.assertEqual(r["routes"][-1]["raised_lower"],10)

    def test_same_protocol_for_weighted_cover(self):
        r = self.cover
        self.assertEqual(r["status"],"proved")
        self.assertEqual(r["baseline"]["upper"],12)
        self.assertEqual(r["graph"]["result"]["point"],[0,1,0])
        self.assertEqual(r["graph"]["result"]["upper"],5)
        self.assertEqual(r["graph"]["result"]["lower"],5)
        self.assertEqual(r["routes"][2]["status"],"unknown")
        for report in (r,self.result):
            upper = node(report,"candidate0")["evidence"]
            self.assertEqual(upper["execution"]["exit"]["checked_points"],0)
            self.assertEqual(upper["revision"]["patch"]["edits"][0]["body"][2][0],"while")
            self.assertEqual(upper["revision"]["parent"],report["host"]["base"])
            self.assertEqual(report["graph"]["proposals"]["candidate0"]["combine_rule"],"project_cost_and_scan")
            self.assertEqual(report["proof"]["runtime_refinement"],"open")

    def test_scan_fallback_does_not_prove_impossibility(self):
        restricted = deepcopy(CAP)
        restricted["constructor"]["guard"] = ["<=",22,"index"]
        action = Study(restricted).actions()[0]
        r = prove(restricted,actions=[action])
        self.assertEqual(r["status"],"open")
        self.assertEqual(r["routes"][1]["comparison"]["upper"],120)
        self.assertEqual(r["routes"][1]["saved_cost"],0)
        scan = r["scan_checks"]["candidate0"]
        self.assertEqual(scan["domain_size"],3)
        self.assertNotIn("ratio",scan)
        self.assertIn(scan["behavior"],r["proof"]["axioms"])
        self.assertIn(self.result["scan_checks"]["candidate0"]["ratio"],self.result["proof"]["axioms"])

    def test_withdrawal_forces_recheck(self):
        r = prove(CAP,withdraw=["initial"])
        self.assertEqual(r["baseline"]["missing"],["global_lower"])
        self.assertNotIn("initial",r["proof"]["leaves"])
        self.assertNotIn("candidate0",r["proof"]["leaves"])
        self.assertEqual(r["graph"]["goals"]["ratio"]["selected"],"apply/route003")
        self.assertEqual(r["graph"]["result"]["point"],[24])
        self.assertIn("selectedRatio",r["proof"]["axioms"])
        self.assertNotEqual(self.result["graph"]["revision"],r["graph"]["revision"])

    def test_agent_structural_edit_is_recompiled_and_rechecked(self):
        action = self.result["allowed"][0]
        cap = self.result["baseline"]["fixed_lower_max_cost"]
        # Start at the host selection, then conditionally move to a cheaper legal index.
        patch = [["state","picked","index"],
                 ["if",["<",cap,["*",5,"index"]],[["update",[["picked",cap//5]]]],[]]]
        r = prove(CAP,actions=[dict(action,body=patch)])
        self.assertEqual(r["status"],"proved")
        self.assertEqual(r["graph"]["result"]["upper"],100)
        self.assertEqual(r["graph"]["proposals"]["candidate0"]["origin"],"agent")
        self.assertEqual(r["graph"]["proposals"]["candidate0"]["edits"]["body"],patch)
        self.assertEqual(r["work"]["executions"],2)
        self.assertFalse(r["scan_checks"])

    def test_bad_candidates_remain_in_the_ledger(self):
        edit = self.result["allowed"][0]
        bodies = [[["let","picked","index"]],
                  [["let","picked",0]],
                  [["let","picked",17],["update",[["index",1]]]],
                  [["state","picked","index"],["while",True,[True],1,[["update",[["picked",1]]]]]],
                  [["let","picked",["fill",500,1]]]]
        r = search(CAP,actions=[dict(edit,body=b) for b in bodies])
        self.assertEqual(r["status"],"open")
        self.assertEqual(r["routes"][1]["saved_cost"],0)
        self.assertEqual(r["work"]["attempted_patches"],5)
        self.assertEqual(r["work"]["executions"],4)
        self.assertGreater(r["work"]["steps"],node(r,"base")["evidence"]["execution"]["counts"]["steps"])
        for i,code in enumerate(("E_ASSERT","E_WRITE","E_RANK","E_ENCODING"),1):
            e = node(r,"candidate"+str(i))["evidence"]
            self.assertEqual(e.get("execution",e)["diagnostic"]["code"],code)

    def test_untrusted_scope_ratio_and_parent(self):
        action = self.result["allowed"][1]
        for change in [dict(scope="local"),dict(ratio=3),dict(value=120),dict(add="forged"),
                       dict(parent="stale"),dict(unit="hours"),dict(active=["d12"])]:
            with self.subTest(change=change), self.assertRaises(Diagnostic):
                search(CAP,actions=[dict(action,**change)])
        for spec in (COVER,dict(CAP,ratio=3),dict(CAP,allow=["change_program"]),dict(CAP,fuel=500)):
            with self.assertRaisesRegex(Diagnostic,"E_STALE"):
                search(spec,actions=[action])
        for change in (dict(direction="maximize"),dict(guarantee="optimal")):
            with self.assertRaisesRegex(Diagnostic,"E_AUTHORITY"):
                search(dict(CAP,model=dict(CAP["model"],**change)))
        with self.assertRaisesRegex(Diagnostic,"E_AUTHORITY"):
            locked = dict(CAP,allow=[])
            search(locked,actions=[dict(action,parent=Study(locked).parent)])

    def test_budget_missing_premises_and_exhaustion(self):
        zero = search(CAP,budget=0)
        self.assertEqual(zero["baseline"]["missing"],["feasible_point","global_lower"])
        self.assertFalse(any(zero["work"].values()))
        inspect = search(CAP,budget=3)
        self.assertEqual(inspect["baseline"],self.result["baseline"])
        self.assertEqual(inspect["outcome"],"budget_exhausted")
        self.assertEqual(inspect["work"]["executions"],1)
        self.assertEqual(inspect["allowed"],self.result["allowed"])
        locked = search(dict(CAP,allow=[]))
        self.assertEqual(locked["needs"],["cheaper_point_or_stronger_global_lower"])
        self.assertEqual(locked["allowed"],[])
        empty = search(dict(CAP,seed=[],allow=[]))
        self.assertEqual(empty["needs"],["global_lower"])
        short = search(dict(CAP,fuel=1,allow=[]))
        self.assertEqual(short["needs"],["feasible_point"])
        self.assertEqual(node(short,"base")["evidence"]["execution"]["diagnostic"]["code"],"E_FUEL")
        enough = search(dict(CAP,seed=["d12"]))
        self.assertEqual(enough["work"]["executions"],1)
        self.assertEqual(enough["allowed"],[])
        self.assertEqual(enough["status"],"awaiting_lean")

    def test_rational_thresholds_and_zero_without_division_by_lower(self):
        for n,d in [(1,1),(3,2),(5,3),(7,4)]:
            for u in range(10):
                for l in range(u+1):
                    goal = residual(u,l,Fraction(n,d))
                    for x in range(20):
                        self.assertEqual(x<=goal["fixed_lower_max_cost"],d*x<=n*l)
                        self.assertEqual(x>=goal["fixed_upper_min_bound"],d*u<=n*x)
        self.assertTrue(residual(0,0,Fraction(2))["sufficient"])
        self.assertFalse(residual(1,0,Fraction(2))["sufficient"])
        for pair in [(1,-1),(-1,0),(2,3)]:
            with self.assertRaisesRegex(Diagnostic,"E_PREMISE"):
                residual(*pair,Fraction(2))
        r = prove(dict(COVER,ratio={"rat":[3,2]}),budget=3)
        self.assertEqual(r["baseline"]["gap"],{"rat":[9,2]})
        self.assertEqual(r["baseline"]["fixed_lower_max_cost"],7)
        self.assertEqual(r["baseline"]["fixed_upper_min_bound"],8)
        self.assertEqual(r["status"],"open")
        self.assertNotIn("selectedRatio",r["proof"]["axioms"])
        self.assertIn("comparison0Targets",r["proof"]["axioms"])

    def test_lean_rejects_forged_bound_wrong_threshold_and_local_region(self):
        source,names,_,_,_ = _module(CAP,search(CAP,budget=3))
        for original,changed in [('Gap.Lower host 50','Gap.Lower host 60'),
                                 ('Gap.Targets 120 50 2 1 100 60','Gap.Targets 120 50 2 1 101 60'),
                                 ('host.scenarios[0]', 'host.scenarios[2]')]:
            self.assertIn(original,source)
            status,_,_ = kernel.check_module(kernel.ROOT,source.replace(original,changed),names)
            self.assertNotEqual(status,"accepted")

    def test_replay_rejects_changed_archive_even_if_success_unchanged(self):
        r = prove(COVER,actions=[])
        self.assertEqual(prove(COVER,actions=[],replay=r),r)
        fake = deepcopy(r)
        fake["work"]["executions"] = 0
        with self.assertRaisesRegex(Diagnostic,"E_REPLAY"):
            prove(COVER,actions=[],replay=fake)
