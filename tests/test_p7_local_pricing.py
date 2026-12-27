"""Lift local cuts with non-consecutive row and column IDs into global proofs."""
from copy import deepcopy
from importlib.util import find_spec
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless

from orproof import packing
from tests.p7 import pricing_search as search, pricing_replay

# z is in a separate component. pick is neither the first nor the last row.
# bridge connects two odd cycles but does not tighten the fractional optimum.
PAIR = b"""NAME pair
ROWS
 N cost
 G ab
 G bc
 E pick
 G ac
 L bridge
 G de
 G ef
 G df
COLUMNS
 m 'MARKER' 'INTORG'
 z pick 1
 a cost 1 pick 1
 a ab 1 ac 1
 a bridge 1
 b cost 1 ab 1
 b bc 1
 c cost 1 bc 1
 c ac 1
 d cost 1 de 1
 d df 1 bridge 1
 e cost 1 de 1
 e ef 1
 f cost 1 ef 1
 f df 1
 m 'MARKER' 'INTEND'
RHS
 r pick 1 bridge 2
 r ab 1 ac 1
 r bc 1 de 1
 r df 1 ef 1
BOUNDS
 UP u z 1
 UP u a 1
 UP u b 1
 UP u c 1
 UP u d 1
 UP u e 1
 UP u f 1
ENDATA
"""
POINT = b"=obj= 4\na 1\nb 1\nd 1\ne 1\n"


def propose(**kwargs):
    warm = json.dumps(dict(model=packing.digest(PAIR),scale=1,cuts=[],weights=[])).encode()
    events = []
    p = search.propose(PAIR,warm,17,0,events.append,**kwargs)
    return p,events


@skipUnless(find_spec("highspy"),"optional HiGHS proposal generator")
class LocalPricing(TestCase):
    def test_reject_partial_configuration(self):
        for bad in (dict(local_rounds=-1),dict(refinements=1),dict(hold_prices=True)):
            with self.assertRaises(ValueError):
                propose(**bad)

    def test_fixed_and_explored_prices(self):
        fixed,events = propose(local_rounds=4,refinements=1,hold_prices=True)
        searched,walk = propose(local_rounds=4,refinements=1)
        self.assertEqual({tuple(c[0]) for c in fixed["cuts"]},{(0,1,3),(5,6,7)})
        self.assertEqual(fixed["prices"],searched["prices"])
        self.assertEqual([e["rank"][0] for e in events if e["event"]=="epoch"],[4,4])
        for kind in ("trial","separation_input"):
            self.assertEqual(sum(e["event"]==kind for e in events),
                             sum(e["event"]==kind for e in walk))
        self.assertTrue(any(any(v for _,v in e["prices"]) for e in walk if e["event"]=="trial"))
        self.assertFalse(any(any(v for _,v in e["prices"]) for e in events if e["event"]=="trial"))

    def test_wrong_local_parent_and_deleted_cut(self):
        proof,_ = propose(local_rounds=4)
        for edit in ("self","delete","unrelated_bound"):
            bad = deepcopy(proof)
            if edit=="delete":
                bad["cuts"].pop()
            elif edit=="self":
                bad["cuts"][0][0][0] = 8
            else:
                bad["cuts"][0][1] = [0]
            with self.assertRaises(ValueError):
                pricing_replay.plan(PAIR,POINT,json.dumps(bad).encode())

    def test_original_and_strengthened_kernel_replays(self):
        with TemporaryDirectory() as tmp:
            for mode,options,lower in [("original",{},3),("refined",dict(local_rounds=4,refinements=1),4)]:
                proof,events = propose(**options)
                data = json.dumps(proof).encode()
                checked = pricing_replay.replay(PAIR,POINT,data,Path(tmp)/mode)
                self.assertEqual((checked["lower"],checked["upper"]),(lower,4))
                self.assertEqual(checked["original_model_kernel_proof"],"open")
                self.assertEqual(checked["certificate"],packing.digest(data))
