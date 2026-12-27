"""A proved linear bound can feed several later goals, including a split."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tests.p7 import machine_trial as trial, price_obligations as po
from tests.p7.machine_controls import OMIT
from tests.test_p7_price_obligations import COVER, goal, witness

MODEL = COVER.replace(b"y price 1",b"y price 2")


def chain():
    # x+y >= 1. For z>=1 the claim follows directly. If z<=0 add
    # x+y >= 1 to two copies of each other edge, then round 5/3 up.
    parts = [dict(form=[[1,1],[2,1]],bound=1),
             dict(form=[[1,1],[2,1],[3,1]],bound=2,uses=[0],split=[[0,1],[3,-1]]),
             dict(form=[[1,1],[2,2],[3,1]],bound=2,uses=[1])]
    proofs = dict(part0=witness([[0,1]],1),
                  part1Left=dict(witness([],2,[1]),multiplier=1),
                  part1Right=dict(witness([[1,2],[2,2]],5,[1],scale=3),multiplier=1),
                  part2=witness([[5,1]],2,[1]),
                  globalBound=witness([],2,[1]))
    return dict(source=OMIT,parts=parts,witnesses=proofs)


def run_chain(out):
    out.mkdir(parents=True,exist_ok=False)
    ref = chain()
    first = deepcopy(ref)
    del first["witnesses"]["part1Right"]
    bad = deepcopy(ref)
    bad["witnesses"]["part1Right"]["numerator"] += 1
    parent = None
    results = []
    for tag,doc in (("missing",first),("wrong",bad),("corrected",ref)):
        step = out/tag
        r = trial.audit(MODEL,doc,step/"initial",parent=parent)
        trial.cold(step/"initial",step/"cold",r["request"])
        parent = r["request"]
        results.append(r)
    return results


class Dependencies(TestCase):
    def test_independent_expected_graph(self):
        doc = chain()
        program = dict(parts=doc["parts"],point=[1,0,1])
        for kind in ("optimal","lower","upper"):
            goals = po.statement(MODEL,goal(MODEL,kind,2),program)
            graph = {g["name"]:g["depends"] for g in goals}
            expected = dict(mapping=[])
            root = ["mapping"]
            if kind!="lower":
                expected.update(candidate=["mapping"])
                root.append("candidate")
            if kind!="upper":
                expected.update(part0=["mapping"],part1Left=["mapping","part0"],
                                part1Right=["mapping","part0"],part1=["part1Left","part1Right"],
                                part2=["mapping","part1"],globalBound=["mapping","part2"])
                root.append("globalBound")
            expected["resultFromBytes"] = root
            self.assertEqual(graph,expected)

    def test_reject_branch_escape_cycles_and_dangling_refs(self):
        for invalid in ([1],[2],[-1],[0,0],[False],["part0Left"],[1.0],None):
            doc = chain()
            doc["parts"][1]["uses"] = invalid
            with self.assertRaisesRegex(ValueError,"part1"):
                po.statement(MODEL,goal(MODEL,"lower",2),dict(parts=doc["parts"],point=[]))
        for key in ("part0","part1Left","part1Right","part2","globalBound"):
            doc = chain()
            del doc["witnesses"][key]
            _,missing,src,_ = po.generate(MODEL,goal(MODEL,"lower",2),
                                          dict(parts=doc["parts"],point=[]),doc["witnesses"])
            self.assertEqual(missing,[key])
            self.assertIsNone(src)

    def test_shared_parent_preserves_order_and_disallows_zero_weights(self):
        doc = chain()
        parts = doc["parts"]
        parts.append(dict(form=[],bound=0,uses=[1,0]))
        program = dict(parts=parts,point=[])
        lower = goal(MODEL,"lower",2)
        graph = {n["name"]:n["depends"] for n in po.statement(MODEL,lower,program)}
        self.assertEqual(graph["part3"],["mapping","part1","part0"])
        self.assertEqual(graph["globalBound"],["mapping","part2","part3"])
        doc["witnesses"]["part3"] = witness([],0,[1,0])
        with self.assertRaisesRegex(ValueError,"unused dependence"):
            po.generate(MODEL,lower,program,doc["witnesses"])

    def test_machine_repair_preserves_execution(self):
        with TemporaryDirectory() as tmp:
            a,b,c = run_chain(Path(tmp)/"case")
        self.assertEqual([a["status"],b["status"],c["status"]],["open","invalid_witness","accepted"])
        self.assertEqual([a["first_failure"],b["first_failure"]],["part1Right"]*2)
        self.assertEqual([a["lower"],b["lower"],c["lower"]],[None,None,2])
        self.assertEqual({x["upper"] for x in (a,b,c)},{2})
        self.assertEqual(len({x["trace"] for x in (a,b,c)}),1)
        self.assertEqual((c["parent"],b["parent"]),(b["request"],a["request"]))
        self.assertIn("certifiedResult",c["optimal"]["axioms"])
