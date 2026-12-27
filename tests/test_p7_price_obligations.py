"""Public calibration controls. Reference obligations are outside the generator."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof import packing
from tests.p7 import price_obligations as po
from tests.p7 import pricing_recovery
from orproof import packing_proposal
from tests.test_p7_block_neighborhood import MODEL as ASSIGNMENT


CHOOSE = b"""NAME choose
ROWS
 N price
 E link
COLUMNS
 m 'MARKER' 'INTORG'
 x price 5 link 1
 y price 2 link 1
 m 'MARKER' 'INTEND'
RHS
 rhs link 1
BOUNDS
 UP u x 1
 UP u y 1
ENDATA
"""
COVER = b"""NAME triangle
ROWS
 N price
 G ab
 G bc
 G ac
COLUMNS
 m 'MARKER' 'INTORG'
 x price 1 ab 1
 x ac 1
 y price 1 ab 1
 y bc 1
 z price 1 bc 1
 z ac 1
 m 'MARKER' 'INTEND'
RHS
 rhs ab 1 bc 1
 rhs ac 1
BOUNDS
 UP u x 1
 UP u y 1
 UP u z 1
ENDATA
"""


def goal(raw,kind,value):
    return dict(model=packing.digest(raw),kind=kind,value=value)


def witness(ids,n,weights=(),scale=1):
    return dict(rows=ids,scale=scale,numerator=n,weights=list(weights))


def controls():
    yield ("choose", CHOOSE, 2,
           dict(point=[0,1],parts=[dict(form=[],bound=0),dict(form=[[2,-3]],bound=-3)]),
           dict(part0=witness([],0),part1=witness([[5,3]],-3),
                globalBound=witness([[1,5]],2,[1,1])))
    yield ("assignment", ASSIGNMENT, 0,
           dict(point=[0,1,1,0,0,0,1],parts=[dict(form=[[1,1]],bound=0),dict(form=[[4,1]],bound=0)]),
           dict(part0=witness([[8,1]],0),part1=witness([[14,1]],0),
                globalBound=witness([],0,[1,1])))
    yield ("cover", COVER, 2,
           dict(point=[1,1,0],parts=[dict(form=[[1,1],[2,1],[3,1]],bound=2)]),
           dict(part0=witness([[0,1],[1,1],[2,1]],3,scale=2),
                globalBound=witness([],2,[1])))


class Calibration(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_goal_dependencies(self):
        for name,raw,z,p,w in controls():
            local = ["part0"] if name=="cover" else ["part0","part1"]
            for kind,expected in [("upper",["candidate"]),("lower",local+["globalBound"]),
                                  ("optimal",["candidate",*local,"globalBound"])]:
                graph = po.statement(raw,goal(raw,kind,z),p)
                self.assertEqual([g["name"] for g in graph],["mapping",*expected,"resultFromBytes"])
                self.assertEqual(graph[-1]["depends"],["mapping",*[x for x in expected if x not in local]])
                if kind!="upper":
                    self.assertEqual(graph[-2]["depends"],["mapping",*local])

    def test_invalid_input(self):
        _,raw,z,p,w = next(controls())
        g = goal(raw,"optimal",z)
        with self.assertRaisesRegex(ValueError,"source model"):
            po.generate(raw.replace(b"link 1\nBOUNDS",b"link 0\nBOUNDS"),g,p,w)
        for change in [dict(point=[True,0]),dict(unknown=[]),dict(parts=[dict(form=[[1,"x"]],bound=0)])]:
            with self.assertRaises(ValueError):
                po.generate(raw,g,dict(p,**change),w)
        with self.assertRaises(ValueError):
            po.generate(raw,g,p,dict(w,globalBound=witness([[1,5]],2,[1,0])))
        with self.assertRaises(ValueError):
            po.generate(raw,goal(raw,"upper",2),p,w)

    def test_missing_wrong_repaired_cold(self):
        for name,raw,z,p,w in controls():
            with self.subTest(model=name):
                g = goal(raw,"optimal",z)
                cut = "part1" if name=="choose" else "part0"
                missing = po.audit(raw,g,p,{k:v for k,v in w.items() if k!=cut},self.root/name/"open")
                self.assertEqual((missing["status"],missing["missing"]),("open",[cut]))
                self.assertNotIn("axioms",missing)
                wrong = deepcopy(p)
                wrong["parts"][int(cut[-1])]["bound"] += 1
                rejected = po.audit(raw,g,wrong,w,self.root/name/"wrong")
                self.assertEqual((rejected["status"],rejected.get("first_failure")),("invalid_witness",cut))
                self.assertNotIn("axioms",rejected)
                path = self.root/name/"fixed"
                ok = po.audit(raw,g,p,w,path,parent=rejected["request"])
                self.assertEqual(ok["status"],"accepted",ok.get("diagnostic"))
                self.assertIn("resultFromBytes",ok["axioms"])
                with self.assertRaisesRegex(ValueError,"different revision"):
                    po.replay(path,self.root/name/"stale",rejected["request"])
                (path/"Generated.lean").write_text("not a theorem",encoding="utf8")
                cold = po.replay(path,self.root/name/"cold",ok["request"])
                for key in ("request","parent","axioms","source","status"):
                    self.assertEqual(ok[key],cold[key])

    def test_restricted_upper_is_not_lower(self):
        _,raw,z,p,w = next(controls())
        p["point"] = [1,0]
        p["parts"][1]["bound"] = 0
        a = po.audit(raw,goal(raw,"upper",5),p,{},self.root/"upper")
        self.assertEqual(a["status"],"accepted")
        wrong = dict(w,part1=witness([],0),globalBound=witness([[1,5]],5,[1,1]))
        b = po.audit(raw,goal(raw,"lower",5),p,wrong,self.root/"lower")
        self.assertEqual((b["status"],b.get("first_failure")),("invalid_witness","part1"))

    def test_complementary_branches_precede_transfer(self):
        _,raw,z,p,w = list(controls())[-1]
        g = goal(raw,"optimal",z)
        p["parts"][0]["split"] = [[1,1]]
        left = dict(witness([[0,1],[2,1]],2),multiplier=1)
        right = dict(witness([[1,1]],2),multiplier=1)
        partial = dict(part0Left=left,globalBound=w["globalBound"])
        missing = po.audit(raw,g,p,partial,self.root/"missing")
        self.assertEqual(missing["missing"],["part0Right"])
        bad = po.audit(raw,g,p,dict(partial,part0Right=left),self.root/"swap")
        self.assertEqual((bad["status"],bad.get("first_failure")),("invalid_witness","part0Right"))
        ok = po.audit(raw,g,p,dict(partial,part0Right=right),self.root/"split",parent=bad["request"])
        self.assertEqual(ok["status"],"accepted",ok.get("diagnostic"))
        self.assertEqual(ok["obligations"][4]["depends"],["part0Left","part0Right"])
        self.assertEqual(ok["obligations"][5]["depends"],["mapping","part0"])
        with self.assertRaisesRegex(ValueError,"unexpected proof witness"):
            po.generate(raw,g,p,w)

    def test_missing_offset_and_infeasible_point(self):
        _,raw,z,p,w = next(controls())
        for label,program,proof,fail in [
                ("offset",p,dict(w,globalBound=witness([[1,5]],-3,[1,1])),"globalBound"),
                ("point",dict(p,point=[0,0]),w,"candidate"),
                ("index",p,dict(w,part0=witness([[999,1]],0)),"part0")]:
            result = po.audit(raw,goal(raw,"optimal",z),program,proof,self.root/label)
            self.assertEqual((result["status"],result.get("first_failure")),("invalid_witness",fail))

    def test_one_model_through_exchange_split_and_transfer(self):
        _,raw,z,p,w = list(controls())[-1]
        p["parts"][0]["split"] = [[1,1]]
        p["exchange"] = dict(old=[1,1,1],before=3,free=[2],local=[0])
        proof = dict(part0Left=dict(witness([[0,1],[2,1]],2),multiplier=1),
                     part0Right=dict(witness([[1,1]],2),multiplier=1),globalBound=w["globalBound"])
        g = goal(raw,"optimal",z)
        receipt = po.audit(raw,g,p,proof,self.root/"combined")
        self.assertEqual(receipt["status"],"accepted",receipt.get("diagnostic"))
        self.assertEqual(receipt["obligations"][-1]["depends"],
                         ["mapping","columnMap","improvement","restoration","candidate","globalBound"])
        for label,q in [
            ("restoration",dict(p,point=[0,1,1])),
            ("columnMap",dict(p,exchange=dict(p["exchange"],free=[2,2],local=[0,0]))),
            ("improvement",dict(p,exchange=dict(p["exchange"],before=4)))]:
            failed = po.audit(raw,g,q,proof,self.root/label)
            self.assertEqual((failed["status"],failed.get("first_failure")),("invalid_witness",label))
            self.assertEqual(failed["obligations"][-1]["status"],"unverified")
        with self.assertRaisesRegex(ValueError,"restricted edit"):
            po.statement(raw,goal(raw,"lower",2),p)

    def test_reopen_equality_alternatives(self):
        for raw,initial,expected in [(CHOOSE,[0],[0,1]),(ASSIGNMENT,[0,3,6],list(range(7))),
                                     (ASSIGNMENT,[0],[0,2,4]),(ASSIGNMENT,[6],[6])]:
            data = packing_proposal.parse(raw)
            self.assertEqual(pricing_recovery.expand_links(data,initial),expected)
