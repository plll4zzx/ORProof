"""The replay has to account for unfavorable observations as well as admitted scores."""
from copy import deepcopy
from unittest import TestCase

from . import trial_controls as review


class TrialControls(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = review.decision._read(review.bound.BASE/"close-04/trial-controls.json",
                                           "07c895f6d086df7847130889897328efc0187793ac445188571889287ecde454")
        with review.candidate.checkout(review.migration.CLIENT_FIX) as root:
            cls.archive = review.json.loads((root/"examples/portfolio/repeated-results.json").read_bytes())

    def test_frozen_comparisons(self):
        checks = review.assess(self.record)
        self.assertEqual(set(checks),{"S31","S33"})
        result = checks["S33"]["independent"][1]
        self.assertEqual(result["worse"],9)
        self.assertEqual([v[5] for v in result["worst"]],[0,1,2])

    def test_cannot_suppress_a_loss_or_deterioration(self):
        for name,key,value in (("flow -> cooperative","deltas",[]),("flow -> cooperative","worse",0),
                               ("cooperative -> no_rewrite","lost",0),("direct -> flow","gained",0)):
            summary = deepcopy(self.archive["summary"])
            summary["tiers"][2]["contrasts"][name][key] = value
            with self.subTest(name=name,key=key), self.assertRaises(ValueError):
                review.paired(self.archive,summary)

    def test_no_selective_reporting(self):
        for key in self.record["observed"]["errors"]:
            changed = deepcopy(self.record)
            changed["observed"]["errors"][key] = ["accepted",""]
            with self.subTest(key=key), self.assertRaises(ValueError):
                review.assess(changed)

    def test_pins_and_effects(self):
        for path,value in ((("prior",),"other"),(("observed","final",1),"other"),
                           (("observed","summary","trials"),135),(("observed","schedule"),"other"),
                           (("observed","effects","external_calls"),1),(("observed","effects","solves"),1),
                           (("observed","effects","writes"),1),(("observed","cpu_ns"),0)):
            changed = deepcopy(self.record)
            target = changed
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                review.assess(changed)
