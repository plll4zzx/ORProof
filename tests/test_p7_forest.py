"""Physical work, logical coverage, original-region theorem, and reproducible planning."""
from copy import deepcopy
from fractions import Fraction
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic
from library.flow import solve, verify
from tests.p7.evidence import Mismatch
from tests.p7.facility import network, parse, study
from tests.p7.facility_forest import combined_tree, run, schedule, unit_prices
from tests.p7.forest_selection import candidates, cost, network_key, projected, protocol, train
from tests.p7.facility_selection import prefixes
from tests.p7.shipping import certify

CASE = b"3 3 6 7 5 6 3 10 3 9 10 6 1 4 6 7 2 10 10 3"
EVEN = b"2 2  5 5  5 10  1 0 100 1 100 0"
SHARED = dict(kind="shared",first=1)


class Forest(TestCase):
    def test_physical_root_one_logical_two_and_original_model_lean(self):
        with patch("tests.p7.facility_forest.solve",wraps=solve) as solver:
            r = run(CASE,SHARED,5)
            self.assertEqual(solver.call_count,5)
        self.assertEqual(r["merge"]["usage"],dict(work=5,checks=6))
        self.assertEqual(r["merge"]["providers"],dict(lower="index",upper="max_loss"))
        a,b = r["trees"].values()
        self.assertEqual(a["nodes"][0]["ref"],b["nodes"][0]["ref"])
        self.assertNotEqual(a["nodes"][0]["split"],b["nodes"][0]["split"])
        with patch("tests.p7.facility_forest.solve",side_effect=AssertionError("solve on replay")):
            checked = run(CASE,SHARED,5,saved=r)
        exported = combined_tree(checked)
        self.assertEqual(cost(exported["lower"]),Fraction(89,3))
        self.assertEqual(cost(exported["upper"]),30)
        proof = certify(parse(CASE),[exported])
        self.assertIn("twice0",proof["axioms"])
        self.assertEqual(proof["scope"]["unique_leaves"],2)

    def test_restart_charged_even_if_identical_and_full_replay(self):
        plan = dict(kind="restart",first=1)
        report = run(CASE,plan,6)
        self.assertEqual(report["merge"]["usage"],dict(work=6,checks=6))
        self.assertEqual(report["pool"][0],report["pool"][3])
        self.assertEqual(report["trees"]["index"]["nodes"][0]["ref"],3)
        with self.assertRaisesRegex(Mismatch,"/scope"):
            run(CASE,SHARED,6,saved=report)
        changed = deepcopy(report)
        changed["pool"].pop(3)
        with self.assertRaises((Diagnostic,Mismatch)):
            run(CASE,plan,6,saved=changed)

    def test_no_unchecked_root_child_or_stale_scope(self):
        original = run(CASE,SHARED,5)
        for damage in ("root","omit","network","fee","reuse","physical","logical","choice","issuer"):
            bad = deepcopy(original)
            tree = bad["trees"]["index"]
            if damage == "root":
                tree["nodes"][0]["ref"] = 1
            if damage == "omit":
                tree["nodes"].pop()
            if damage == "network":
                bad["pool"][0]["network"] = bad["pool"][1]["network"]
            if damage == "fee":
                tree["nodes"][0]["offset"] = 1
            if damage == "reuse":
                tree["nodes"][1]["ref"] = 0
            if damage == "physical":
                bad["merge"]["usage"]["work"] -= 1
            if damage == "logical":
                bad["merge"]["usage"]["checks"] -= 1
            if damage == "choice":
                tree["nodes"][0]["split"] = 1
            if damage == "issuer":
                bad["merge"]["providers"]["lower"] = "max_loss"
            with self.subTest(damage=damage), self.assertRaises((Diagnostic,Mismatch)):
                run(CASE,SHARED,5,saved=bad)
        with self.assertRaisesRegex(Mismatch,"scope"):
            run(CASE.replace(b"6 7",b"6 8"),SHARED,5,saved=original)

    def test_switch_keeps_frontier_and_rejects_spurious_stagnation(self):
        plan = dict(kind="continue",patience=1)
        r = run(EVEN,plan,7)
        tree = r["trees"]["continue"]
        self.assertEqual([a["choice"] for a in tree["moves"]],["max_loss","index"])
        self.assertEqual([a["node"] for a in tree["moves"]][0],0)
        self.assertNotEqual(tree["moves"][1]["node"],0)
        self.assertEqual(sum(not x["path"] for x in tree["nodes"]),1)
        tree["moves"][1]["stale"] = 0
        with self.assertRaisesRegex(Mismatch,"stale"):
            run(EVEN,plan,7,saved=r)

    def test_unit_proposal_matches_flow_solver_and_requires_nonbinding_capacities(self):
        ins = parse(EVEN)
        for path in [(), ((0,0),), ((1,1),), ((0,0),(1,0))]:
            net,*_ = network(ins,path)
            a,b = verify(net,unit_prices(net,2,2)),verify(net,solve(net))
            self.assertEqual(a["status"],b["status"])
            if "value" in a:
                self.assertEqual(a["value"],b["value"])
        restricted = EVEN.replace(b"5 5",b"1 5")
        for raw,backend in ((EVEN,"unit_prices"),(restricted,"transshipment")):
            r = run(raw,SHARED,5)
            self.assertEqual(r["backend"],backend)
            with patch("tests.p7.facility_forest.unit_prices",side_effect=AssertionError("re-solved")):
                self.assertEqual(run(raw,SHARED,5,saved=r),r)

    def test_every_plan_prefix_matches_fresh_work_and_bounds(self):
        spec = dict(protocol(),training=["test"],flow_nodes=7,patience=[1,3])
        curve = {}
        for p in candidates(spec):
            r = run(CASE,p,7)
            if p["kind"] in ("single","continue"):
                key = p.get("rule") or "continue"+str(p["patience"])
                curve[key] = prefixes(next(iter(r["trees"].values())))
            lo,hi,n,k = projected(p,7,curve)
            m = r["merge"]
            self.assertEqual((lo,hi,n,k),(cost(m["lower"]),cost(m["upper"]),
                                           m["usage"]["work"],m["usage"]["checks"]))
            if p["kind"] == "single":
                old = study(CASE,3,rule=p["rule"])
                for name in ("lower","upper","decision"):
                    self.assertEqual(m[name],old[name])

    def test_network_groups_ignore_renumbering_and_fixed_fees(self):
        base = network_key(parse(EVEN))
        reindexed = b"2 2 5 20  5 15 1 100 0 1 0 100"
        self.assertEqual(base,network_key(parse(reindexed)))
        self.assertNotEqual(base,network_key(parse(EVEN.replace(b"100",b"88"))))

    def test_single_strategy_is_selectable_and_selection_replayed(self):
        spec = dict(protocol(),training=["a"])
        data = {"a":b"1 1 2 0 1 0"}
        trained = train(spec,data)
        decision = trained["decision"]
        self.assertEqual(len(decision["ranking"]),36)
        self.assertEqual(decision["ranking"][decision["selected"]]["plan"]["kind"],"single")
        with patch("tests.p7.facility_forest.unit_prices",side_effect=AssertionError("unexpected solve")):
            self.assertEqual(train(spec,data,trained),trained)
            decision["ranking"].pop()
            with self.assertRaisesRegex(Mismatch,"ranking"):
                train(spec,data,trained)

    def test_malformed_plans_and_infeasibility(self):
        for plan in (dict(kind="shared",first=16),dict(kind="continue",patience=True),
                     dict(kind="single",rule="free"),dict(kind="restart",first=-1),None):
            with self.assertRaises(Mismatch):
                schedule(plan,31)
        r = run(b"1 1 1 2 4 0",SHARED,5)
        self.assertEqual(r["merge"]["status"],"infeasible")
        self.assertEqual(r["merge"]["usage"],dict(work=1,checks=2))
        self.assertIsNone(r["merge"]["decision"])
