"""Search completeness, certified bounds and delayed branch evaluation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof.driver import ROOT, study


class Abstraction(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        self.entry = ROOT/"examples/p7/construction/SearchRun.orp"
        self.src = self.entry.read_text()

    def check(self,key,source,action="evaluate"):
        return study(None,source,self.out/key,action=action,entry=self.entry)

    def test_pruning_and_enumeration(self):
        r = self.check("base",self.src)
        self.assertEqual(r.get("output"),dict(result=dict(winner=2,visits=2),
                         exhaustiveCost=2,candidates=4),r.get("issue"))
        self.assertEqual(r["fold_correspondence"],["Search"])
        unpruned = self.src.replace("fork(4,","fork(0,").replace("4 <= lesser(4,5)","0 <= lesser(4,5)")
        r = self.check("loose",unpruned)
        self.assertEqual(r.get("output"),dict(result=dict(winner=2,visits=4),
                         exhaustiveCost=2,candidates=4),r.get("issue"))

    def test_coverage_and_bounds(self):
        cases = [("incomplete",self.src.replace("x <= 5","x <= 6"),"exhaustive"),
                 ("false",self.src.replace("fork(4,","fork(5,").replace(
                     "4 <= lesser(4,5)","5 <= lesser(4,5)"),"trusted"),
                 ("seed",self.src.replace("Best(5,0)","Best(1,0)"),"certified")]
        for key,source,goal in cases:
            with self.subTest(key=key):
                r = self.check(key,source)
                self.assertEqual(r["issue"].get("lemma"),goal,r["issue"])
                self.assertNotIn("output",r)

    def test_scope(self):
        src = """math v1
def plus(x:Nat) : Fn[Nat,Nat] = lambdaOf(Nat,y,x + y)
def applyTo(f:Fn[Nat,Nat],n:Nat) : Nat = f(n)
emit result() : Nat = applyTo(plus(2),3)
"""
        ok = self.check("good",src)
        self.assertEqual(ok.get("output"),dict(result=5),ok.get("issue"))
        for i,broken in enumerate([src.replace("Nat,y,","Nat,x,"),
                                    src.replace("= f(n)","= f(y)")]):
            bad = self.check(f"bad{i}",broken)
            self.assertEqual(bad["issue"]["stage"],"parse")
        tree = (self.entry.parent/"SearchTree.orp").read_text()
        bad = self.check("leak",tree.replace("inr hit","inr other"),"lemmas")
        self.assertEqual(bad["issue"]["stage"],"parse")

    def test_dynamic_schedule(self):
        entry = self.entry.parent/"SpacingRun.orp"
        data = entry.parent/"weights.json"
        for i,(weights,bits,gain) in enumerate([(None,[True,False,True,False,True],14),
                                                 ([],[],0),([5,5],[True,False],5)]):
            if weights is not None:
                data = self.out/f"input{i}.json"
                data.write_text('{"weights":'+str(weights)+'}')
            result = study(None,entry.read_text(),self.out/f"table{i}",entry=entry,action="evaluate",
                           data_path=data)
            self.assertEqual(result.get("output"),
                             dict(schedule=dict(bits=bits,gain=gain),checkedGain=gain,collisions=0),
                             result.get("issue"))

    def test_broken_recurrence(self):
        entry = self.entry.parent/"Spacing.orp"
        src = entry.read_text()
        for i,(before,after,goal) in enumerate([
                ("w + gain(p)","w + gain(p) + 1","step"),
                ("cons(btrue,bits(p))","cons(bfalse,bits(p))","attainable")]):
            with self.subTest(goal=goal):
                bad = study(None,src.replace(before,after),self.out/f"mutant{i}",entry=entry,
                            action="lemmas")
                self.assertEqual(bad["issue"].get("lemma"),goal,bad.get("issue"))
                self.assertNotIn("output",bad)

    def test_triangle(self):
        entry = self.entry.parent/"FacilityRun.orp"
        good = study(None,entry.read_text(),self.out/"facility",entry=entry,action="evaluate")
        self.assertEqual(good.get("output"),dict(halfUnits=3,roundedSites=dict(a=1,b=1,c=1),
                         roundedCount=3,exactCount=2),good.get("issue"))
        module = entry.parent/"Facility.orp"
        for key,before,after,goal in [
                ("insufficient","Sites(0,1,1)","Sites(0,0,1)","reducedBest"),
                ("tooStrong","lower(half,count,3)","lower(half,count,4)","relaxationBound")]:
            bad = study(None,module.read_text().replace(before,after),self.out/key,
                        entry=module,action="lemmas")
            self.assertEqual(bad["issue"].get("lemma"),goal,bad.get("issue"))

    def test_reward_streams(self):
        entry = self.entry.parent/"OnlineRun.orp"
        for i,(xs,first,best) in enumerate([([1,10],1,10),([1,2,9],1,9),([],0,0)]):
            data = self.out/f"reward{i}.json"
            data.write_text('{"rewards":'+str(xs)+',"maxReward":10}')
            r = study(None,entry.read_text(),self.out/f"online{i}",entry=entry,action="evaluate",
                      data_path=data)
            self.assertEqual(r.get("output"),dict(immediate=first,hindsight=best),r.get("issue"))

    def test_invalid_rewards(self):
        entry = self.entry.parent/"OnlineRun.orp"
        for i,x in enumerate([0,11]):
            data = self.out/f"invalid{i}.json"
            data.write_text('{"rewards":['+str(x)+'],"maxReward":10}')
            bad = study(None,entry.read_text(),self.out/f"reject{i}",entry=entry,action="evaluate",
                        data_path=data)
            self.assertEqual(bad["issue"].get("lemma"),"rangeOk",bad.get("issue"))
            self.assertNotIn("output",bad)
        module = entry.parent/"Online.orp"
        altered = module.read_text().replace("cons(v,rest) = v","cons(v,rest) = length(rest)")
        bad = study(None,altered,self.out/"future",entry=module,action="lemmas")
        self.assertEqual(bad["issue"].get("lemma"),"future",bad.get("issue"))
