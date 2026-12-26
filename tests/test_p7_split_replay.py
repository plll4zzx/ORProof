"""Reconstruct every candidate from LP observations without loading HiGHS."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from orproof import packing, split_search as search
from tests.test_p7_packed_split import MODEL, POINT


class Decisions(TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        (self.root/"proof").mkdir()
        self.prepared = search.prepare(MODEL,None)
        self.model = packing.digest(MODEL)
        self.meta = dict(model=self.model,point=packing.digest(POINT),warm=None,seed=17,seconds=60,
                         threads=1,highs="fixture",linkage="stream",jobs=1,candidates=2,
                         program=search.program())
        self.events = []

        def emit(event):
            self.events.append(dict(event,seconds=float(len(self.events))))

        def observe(action):
            if action["stage"]=="root":
                obs = dict(values=[0.5]*6)
            else:
                j = action["column"]
                left = action["stage"]=="left"
                ids = ([1+j] if left else [0,2-j])
                dual = [[i,-1.0] for i in ids]+[[i,-0.5] for i in (3,4,5)]
                obs = dict(dual=dual,local=-1.0 if left else 1.0)
            emit(dict(action,objective=-3.0 if "values" in obs else -2.5,
                      status="HighsModelStatus.kOptimal",observation=obs))
            return obs

        def save(i,data):
            (self.root/f"candidate{i}.json").write_bytes(data)

        self.cert,z,selected = search.policy(self.prepared,self.model,2,observe,emit,save)
        self.assertEqual((z,selected),(-2,0))
        self.assertEqual(len(self.events),10)
        self.claim = dict(status="kernel_optimal",lower=-2,upper=-2,original_model_kernel_proof="optimal")
        self.proof = dict(self.claim,model=self.model,point=self.meta["point"],
                          certificate=packing.digest(self.cert),modules=[dict(key="fixture")])

    def seal(self,**changes):
        def put(path,data):
            (self.root/path).write_bytes(data)
            return packing.digest(data)
        trace = b"".join(json.dumps(e).encode()+b"\n" for e in self.events)
        receipt = dict(input=put("input.json",search.encoded(self.meta)),
                       trace=put("trace.jsonl",trace),proof=put("proof/report.json",search.encoded(self.proof)),
                       certificate=put("split.json",self.cert),selected=0,program_correspondence="open",
                       seconds=12.0,**self.claim)
        return put("joint.json",search.encoded(dict(receipt,**changes)))

    def read(self,pin):
        return search.bundle(self.root,pin,MODEL,POINT,None)

    def test_pins_and_scope(self):
        pin = self.seal()
        self.assertEqual(self.read(pin),("stream",self.cert,0,self.proof))
        with self.assertRaisesRegex(ValueError,"wrong joint"):
            self.read("0"*64)
        for raw,point,warm in ((MODEL+b" ",POINT,None),(MODEL,POINT+b" ",None),(MODEL,POINT,b"{}")):
            with self.assertRaisesRegex(ValueError,"wrong model"):
                search.bundle(self.root,pin,raw,point,warm)
        with self.assertRaisesRegex(ValueError,"unsupported split claim"):
            self.read(self.seal(program_correspondence="proved"))
        with self.assertRaisesRegex(ValueError,"conflicting split"):
            self.read(self.seal(upper=-1))
        self.meta["program"]["SparseSplit.lean"]="0"*64
        with self.assertRaisesRegex(ValueError,"revision mismatch"):
            self.read(self.seal())

    def test_omission_order_and_ties(self):
        original = deepcopy(self.events)
        for change in ("missing","swapped","trailing","tie","score","root","clock","fraction"):
            with self.subTest(change=change),self.assertRaises(ValueError):
                self.events = deepcopy(original)
                if change=="missing": del self.events[5:9]
                if change=="swapped": self.events[2],self.events[3] = self.events[3],self.events[2]
                if change=="trailing": self.events.append(self.events[-1])
                if change=="tie": self.events[-1]["selected"]=1
                if change=="score": self.events[8]["numerators"][0]+=1
                if change=="root": self.events[0]["observation"]["values"][0]=0.0
                if change=="clock": self.events[5]["seconds"]=0.0
                if change=="fraction": self.events[1]["at"]=False
                self.read(self.seal())
        self.events = original
        with self.assertRaisesRegex(ValueError,"wrong split selection"):
            self.read(self.seal(selected=1))

    def test_losing_candidate_and_local_scope(self):
        pin = self.seal()
        path = self.root/"candidate1.json"
        saved = path.read_bytes()
        path.write_bytes(self.cert)
        with self.assertRaisesRegex(ValueError,"changed proposal 1"):
            self.read(pin)
        path.write_bytes(saved)
        original = deepcopy(self.events)
        for change in ("local","duplicate","sign","row","nonfinite","zero"):
            with self.subTest(change=change),self.assertRaises(ValueError):
                self.events = deepcopy(original)
                obs = self.events[6]["observation"]
                if change=="local": obs["local"]=-0.5
                if change=="duplicate": obs["dual"].append(obs["dual"][-1])
                if change=="sign": obs["dual"][0][1]=1.0
                if change=="row": obs["dual"].append([6,-1.0])
                if change=="nonfinite": obs["local"]=float("nan")
                if change=="zero": obs["dual"][0][1]=0.0
                self.read(self.seal())

    def test_different_graph_cannot_issue_replay(self):
        pin = self.seal()
        out = self.root/"cold"
        other = dict(self.proof,modules=[dict(key="other")])
        with patch.object(search.packed_split,"replay",return_value=other),self.assertRaisesRegex(
                ValueError,"kernel replay mismatch"):
            search.replay(self.root,pin,MODEL,POINT,None,out)
        self.assertFalse((out/"replay.json").exists())
