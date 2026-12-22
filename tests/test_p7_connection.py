"""Exercise a declaration-only timetable program against the existing task API."""
from collections import Counter
from copy import deepcopy
from itertools import product
import json
from unittest import TestCase

from core.math import Diagnostic, load
from core.program import run
from formal import kernel
from frontends import task
from tests.p7.unweighted import ROOT


class Connection(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = load(ROOT/"examples/p7/connection/task.json")
        cls.docs = {k: task.source(ROOT,k,v) for k,v in cls.manifest["imports"].items()}

    def inputs(self, *, strict=False, case=None):
        manifest = deepcopy(self.manifest)
        docs = self.docs.copy()
        if strict:
            docs["program"] = docs["program"].replace("finish[i] <= start[j]", "finish[i] < start[j]")
            self.assertNotEqual(docs["program"], self.docs["program"])
        if case is not None:
            docs["instance"] = json.dumps(case)
        for key in ("program","instance"):
            manifest["imports"][key]["sha256"] = kernel.digest(docs[key])
        return manifest, docs

    def test_missing_equal_time_transfer_is_safe_but_suboptimal(self):
        for strict, expected, value in [(False,"proved",14),(True,"refuted",12)]:
            manifest, docs = self.inputs(strict=strict)
            report = task.execute(None,manifest,[],documents=docs,prove=True,array_facts=True)
            local = report["proof"]["local"]
            self.assertEqual((local["array_facts"]["status"],local["proved"],local["pending"]),("proved",29,0))
            self.assertEqual(report["execution"]["exit"]["objective"],value)
            self.assertEqual(report["proof"]["status"],expected)
            self.assertEqual(report["proof"]["family"],"open")
            self.assertEqual(task.execute(None,manifest,[],documents=docs,prove=True,
                                          array_facts=True,saved=report),report)

    def test_replay_requires_the_original_mode(self):
        report = task.execute(ROOT,self.manifest,[],prove=True,array_facts=True)
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            task.execute(ROOT,self.manifest,[],prove=True,saved=report)

    def test_empty_and_tied_menus_against_direct_pairs(self):
        # Enumerate pairs directly. The source model instead uses two bit vectors.
        lists = [q for size in range(3) for q in product(product((0,1),(-1,2)),repeat=size)]
        counts = Counter()
        for a,b in product(lists,repeat=2):
            case = dict(n=len(a),m=len(b),finish=[t for t,_ in a],start=[t for t,_ in b],
                        inbound=[v for _,v in a],outbound=[v for _,v in b])
            choices = [(0,None,None)] + [(v+w,i,j) for i,(t,v) in enumerate(a)
                                         for j,(s,w) in enumerate(b) if t<=s]
            best,i,j = max(choices,key=lambda z:z[0])
            for strict in (False,True):
                manifest, docs = self.inputs(strict=strict,case=case)
                current = task.compile_task(None,manifest,documents=docs)
                result = run(current.revision.program,current.analysis,current.instance)
                value = result["exit"]["objective"]
                if strict:
                    self.assertEqual(result["status"],"counterexample" if value<best else "execution_checked")
                    counts["loss"] += value < best
                else:
                    self.assertEqual((result["status"],value),("execution_checked",best))
                    point = result["output"]["point"]
                    self.assertEqual(list(point["x"]),[int(k==i) for k in range(len(a))])
                    self.assertEqual(list(point["y"]),[int(k==j) for k in range(len(b))])
                    # Count admissible pairs and strict records independently of the trace.
                    # A mark, assertion, score and comparison cost four extra events.
                    records = high = 0
                    for score,_,_ in choices[1:]:
                        if score > high:
                            records += 1
                            high = score
                    lower = len(a)*(8+6*len(b))+12
                    upper = len(a)*(8+11*len(b))+13
                    steps = lower + 4*(len(choices)-1) + records + int(best>0)
                    self.assertEqual(len(result["trace"]),steps)
                    self.assertEqual(result["counts"]["steps"],steps)
                    self.assertLessEqual(lower,steps)
                    self.assertLessEqual(steps,upper)
                    counts["checked"] += 1
                    counts["empty"] += i is None
                    counts["zero_dimension"] += not a or not b
                    counts["ties"] += sum(v==best for v,_,_ in choices)>1
        self.assertEqual(counts,dict(checked=441,empty=117,zero_dimension=41,ties=163,loss=196))
