"""Budget allocation: prefix consistency, locked selection and complete evaluation."""
from copy import deepcopy
from unittest import TestCase
from unittest.mock import patch

from core.math import identity, load
from tests.p7.evidence import Mismatch
from tests.p7.facility import study
from tests.p7.facility_holdout import WINNER, compare_policies, locked, policies, summarize
from tests.p7 import facility_results
from tests.p7.facility_selection import ARCHIVE, cost, limits, prefixes, protocol, rank

RAW = b"2 2  5 5 5 10 1 0 100 1 100 0"


class AllocationStudy(TestCase):
    def test_archived_results_recompute_ties_and_all_regressions(self):
        data = load(facility_results.ARCHIVE)
        self.assertEqual(data["post_hoc"]["usage"], dict(work=558,checks=558))
        eval_data = data["evaluation"]
        self.assertEqual(eval_data["scope"]["selection"],WINNER)
        plans = policies(protocol(),14)
        self.assertEqual(eval_data["scope"]["plans"],plans)
        self.assertEqual(set(eval_data["cases"]),set(protocol()["evaluation"]))
        runs = {label:{key:dict(merge=eval_data["cases"][label][key]) for key in plans}
                for label in protocol()["evaluation"]}
        info = summarize(runs,plans)
        self.assertEqual(info,eval_data["summary"])
        self.assertEqual(info["leaders"],list(plans))
        for row in info["by_policy"].values():
            self.assertEqual((row["optimal"],row["within"]),(0,9))
        for changes in info["allocation_minus_control"].values():
            self.assertGreater(cost(changes["max_loss"]["gap"]),0)
            self.assertLess(cost(changes["index"]["gap"]),0)
        for case in eval_data["cases"].values():
            self.assertEqual(case["allocation"]["providers"],dict(lower="max_loss",upper="max_loss"))
            self.assertEqual(case["allocation"]["usage"]["work"],30)

    def test_all_prefixes_equal_stopped_search_including_cut(self):
        for raw in [RAW,b"2 1 5 5 5 7 1 1 2",b"2 1 3 4.5 5 6.7 6 1 0"]:
            for rule in ("index","max_loss"):
                full = study(raw,15,rule=rule)
                points = prefixes(full)
                for budget in range(len(points)+1):
                    r = study(raw,budget,rule=rule)
                    self.assertEqual(points[min(budget,len(points)-1)],
                                     (cost(r["lower"]),cost(r["upper"]),len(r["nodes"])))

    def test_switch_and_charged_restart_are_frozen(self):
        saved = load(ARCHIVE)
        recorded = saved.pop("id")
        self.assertEqual(identity("facility-selection",saved),recorded)
        self.assertEqual(recorded, WINNER)
        spec = protocol()
        self.assertTrue(set(spec["training"]).isdisjoint(spec["evaluation"]))
        self.assertEqual(len(saved["decision"]["candidates"]),15)
        self.assertEqual(saved["decision"]["selected"],14)
        for k in range(15):
            self.assertEqual(sum(2*n+1 for n in limits(spec,k).values()),30)
        self.assertEqual(policies(spec,14)["allocation"],dict(max_loss=14,index=0))
        with patch("tests.p7.facility_holdout.load",return_value={"id":"foreign"}):
            with self.assertRaisesRegex(Mismatch,"selection"):
                locked(None)

    def test_ties_charge_early_optimum_and_keep_losing_attempts(self):
        spec = dict(protocol(),training=["one"])
        training = {"one":{r:study(b"1 1 2 0 1 0",15,rule=r) for r in spec["baselines"]}}
        out = rank(spec,training)
        self.assertEqual(out["selected"],0)
        self.assertEqual(len(out["candidates"]),15)
        self.assertTrue(all(row["work"]==2 for row in out["candidates"]))

    def test_no_holdout_search_on_replay_or_missing_attempts(self):
        spec = dict(protocol(),evaluation=["a","b","c"])
        runs = {"a":RAW,"b":b"2 1 5 5 5 7 1 1 2","c":b"1 1 2 0 1 0"}
        plans = policies(spec,14)
        result = compare_policies(spec,plans,runs)
        self.assertEqual(len(set(v[0] for v in result["order"].values())),3)
        with patch("tests.p7.facility.solve",side_effect=AssertionError("unexpected search")):
            self.assertEqual(compare_policies(spec,plans,runs,result),result)
            for change in ("omit","policy","charge","time","winner","bound"):
                bad = deepcopy(result)
                row = bad["runs"]["a"]["allocation"]
                if change=="omit":
                    del bad["runs"]["b"]
                elif change=="policy":
                    del row["trials"]["index"]
                elif change=="charge":
                    row["merge"]["usage"]["work"] -= 1
                elif change=="time":
                    row["search_ns"] = True
                elif change=="winner":
                    bad["summary"]["leaders"] = ["allocation"]
                elif change=="bound":
                    row["merge"]["lower"] = 1000
                with self.subTest(edit=change), self.assertRaises(Mismatch):
                    compare_policies(spec,plans,runs,bad)
