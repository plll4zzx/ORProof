"""Exercise shared-column sparse proofs with real kernel acceptance and refusal."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

from core.math import load
from orproof.sparse import SCHEMA, ROOT, parse, study


def chain(n,edit=False):
    # Every row participates in the bound for x_n. No independent blocks.
    rows = [[[0,1],[1,-1]]]+[[[j,1],[j+1,-1]] for j in range(1,n)]
    weights = [2]*n
    if edit:
        i = n//2
        rows[i] = [[j,2*a] for j,a in rows[i]]
        weights[i] = 1
    return dict(schema=SCHEMA,domain="IP",columns=n,rows=rows,objective=[[n,1]],
                certificate=dict(status="optimal",point=[1]*(n+1),value=1,
                                 weights=weights,bound=2,factor=2,lower=1))


class Sparse(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.ip = ROOT/"examples/p7/miplib/sparse-ip.json"
        self.lp = ROOT/"examples/p7/miplib/sparse-lp.json"

    def write(self,name,doc):
        path = self.root/(name+".json")
        path.write_text(json.dumps(doc))
        return path

    def verify(self,name,model,ok=True,**kwargs):
        if isinstance(model,dict):
            model = self.write(name,model)
        r = study(model,self.root/name,**kwargs)
        self.assertEqual(r["status"],"certificate_checked" if ok else "open",r.get("issue"))
        return r

    def test_integer_rounding_and_relaxation(self):
        r = self.verify("round",self.ip,projection=self.lp)
        self.assertEqual(r["transfer"],"unclaimed")
        self.assertEqual(r["original"]["certificate"]["lower"],2)
        self.assertEqual(r["projection"]["certificate"]["point"],[2,3,3])
        self.assertIn("optimal",r["original"]["axioms"])
        self.assertNotEqual(r["original"]["revision"],r["projection"]["revision"])

    def test_infeasible(self):
        model = dict(load(self.lp),rows=[[[1,1]],[[0,1],[1,-1]]])
        r = self.verify("farkas",model)
        self.assertIn("noSolution",r["original"]["axioms"])
        self.assertEqual(r["original"]["certificate"]["status"],"infeasible")
        model["certificate"] = dict(status="infeasible",weights=[0,0],bound=1)
        self.verify("false",model,False)

    def test_open_gap_and_feasible(self):
        doc = chain(3)
        z = doc["certificate"]
        z.update(status="stopped",point=[1,1,1,3],value=3)
        r = self.verify("gap",doc)
        self.assertNotIn("optimal",r["original"]["axioms"])
        z["status"] = "optimal"
        self.verify("claim",doc,False)
        doc["certificate"] = dict(status="feasible",point=z["point"],value=3)
        r = self.verify("point",doc)
        self.assertNotIn("globalBound",r["original"]["axioms"])

    def test_invalid_certificates(self):
        for key,value in (("point",[1,2,1,1]),("weights",[2,0,2]),("value",9),
                          ("lower",2),("factor",0),("bound",3),("status","unknown")):
            with self.subTest(key=key):
                doc = chain(3)
                doc["certificate"][key] = value
                self.verify(key,doc,False)
        doc = chain(3)
        doc["certificate"].update(point=[2,2,2,2],value=2,status="stopped")
        self.verify("fraction",doc,False)

    def test_unbounded_and_wrong_direction(self):
        doc = dict(load(self.lp),objective=[[2,-1]])
        r = self.verify("unbounded",doc)
        self.assertIn("unbounded",r["original"]["axioms"])
        doc["certificate"] = dict(r["original"]["certificate"],ray=[0,0,-1])
        self.verify("wrong",doc,False)

    def test_shape(self):
        for pair in ([4,1],[True,-1],[1,0],[0,4],[2,False]):
            model = chain(3)
            model["rows"][0].append(pair)
            with self.assertRaises(ValueError):
                parse(json.dumps(model).encode())

    def test_incremental(self):
        old = self.write("parent",chain(260))
        doc = chain(260,True)
        r = self.verify("edit",doc,previous=old)
        self.assertTrue(r["cold_checked"])
        phases = load(self.root/"edit/cost.json")["phases"]
        inc,full = phases["incremental"],phases["full"]
        self.assertEqual(inc["budget_bytes"],full["budget_bytes"])
        self.assertEqual((inc["compilations"],full["compilations"]),(2,5))
        self.assertLess(inc["submitted_bytes"],full["submitted_bytes"])
        self.assertEqual(full["reused"],[])
        self.assertEqual(r["original"]["checked_rows"],260)
        self.assertGreater(inc["python_peak_bytes"],0)
        doc["rows"][130][0][1] = 3
        self.verify("invalid",doc,False,previous=old)

    def test_point_invalidates_children(self):
        old = self.write("parent",chain(3))
        doc = chain(3)
        doc["certificate"] = dict(status="feasible",point=[1,1,1,3],value=3)
        self.verify("change",doc,previous=old)
        self.assertFalse(load(self.root/"change/cost.json")["phases"]["incremental"]["reused"])

    def test_rebuild_and_budget(self):
        first = self.verify("first",chain(3))
        before = self.root/"first"
        self.assertEqual(self.verify("again",chain(3),receipt=before),first)
        next((before/"full").glob("*.lean")).write_text("bad")
        self.assertEqual(self.verify("bad",chain(3),False,receipt=before)["issue"]["stage"],"replay")
        self.assertEqual(self.verify("other",chain(3,True),False,receipt=before)["issue"]["stage"],"replay")
        short = self.verify("short",chain(3),False,budget=100)
        self.assertIn("budget",short["issue"]["reason"])
