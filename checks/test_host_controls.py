"""A different tree, foreign input or network capability invalidates a host review."""
from copy import deepcopy
from unittest import TestCase

from . import host_controls as host


class HostControls(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = host.decision._read(host.bound.BASE/"close-05/host-controls.json",
                                         "d308f65fba90ba57b69b0f124100af8b095e14d53bc88e52ae1228a9b0c96b18")
        cls.support = host.evidence(host.bound.BASE)

    def test_approved_staging(self):
        result = host.assess(self.record,self.support)
        self.assertEqual(set(result),{"S14","S19","S22","S23"})
        self.assertEqual(result["S23"],(("disabled","disabled"),))

    def test_no_hidden_cache_or_extension(self):
        for name in ("pkg/library/p7/unlisted.py","data/examples/items.json","objects/cache"):
            altered = deepcopy(self.record)
            altered["observed"]["stages"]["schedule"][name] = "1"*64
            with self.subTest(name=name), self.assertRaises(ValueError):
                host.assess(altered,self.support)

    def test_no_unapproved_effects(self):
        for path,value in ((("denied","foreign"),"allowed"),(("denied","destination"),"allowed"),
                           (("denied","expiry"),"allowed"),(("initial","writes"),1),
                           (("effects","launches"),2),(("effects","outbound"),1),
                           (("failures",0),"ok"),(("changed",),[]),(("excluded",),False),
                           (("cleanup",),False),(("partial",),True),(("untouched",),False)):
            altered = deepcopy(self.record)
            row = altered["observed"]
            for key in path[:-1]:
                row = row[key]
            row[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                host.assess(altered,self.support)

    def test_native_scope_and_prior_binding(self):
        for path in (("S18","result","negative","network"),("S18","commit"),("S21","receipt")):
            support = deepcopy(self.support)
            row = support
            for k in path[:-1]:
                row = row[k]
            row[path[-1]] = "other"
            with self.subTest(path=path), self.assertRaises(ValueError):
                host.assess(self.record,support)
