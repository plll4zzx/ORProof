import random
import unittest
from itertools import product
from pathlib import Path
from orproof import Model,build,solve,verify,load
from linear import verify_lp

def problem(name):
    return Model(Path('models/'+name+'.orp').read_text())
def policy(name):
    return load('algorithms/'+name+'.json')

class Check(unittest.TestCase):
    def test_examples(self):
        for name,opt in [('knapsack',15),('schedule',6),('tsp',34)]:
            m=problem(name)
            for mode in ('fast','exact'):
                c,_=solve(m,policy(mode))
                r=verify(m,c)
                self.assertLessEqual(r['lower'],opt)
                self.assertGreaterEqual(r['upper'],opt)
                if mode=='exact': self.assertEqual((r['lower'],r['upper']),(opt,opt))
    def test_reject(self):
        m=problem('schedule')
        with self.assertRaises(ValueError): build(m,policy('invalid'))
        with self.assertRaises(ValueError): build(m,dict(policy('exact'),order='top_k'))
        for t in ['empty','cut','point',['m[0]',['open']]]:
            with self.assertRaises(ValueError): verify(m,{'point':None,'tree':t})
        c,_=solve(m,policy('exact'))
        c['point']['m[0]']=99
        with self.assertRaises(ValueError): verify(m,c)
        with self.assertRaises(ValueError): Model('param a = [1,2]\nvar i in 0..2\nminimize a[i]')
    def test_no_witness(self):
        m=problem('impossible')
        for n,s in ((0,'unknown'),('full','infeasible')):
            c,_=solve(m,dict(policy('fast'),budget=n))
            self.assertEqual(verify(m,c)['status'],s)
    def test_rational_lp(self):
        m=load('models/cover.lp.json')
        p=load('models/cover.witness.json')
        self.assertEqual(verify_lp(m,p)['lower'],'2/3')
        self.assertEqual(verify_lp(m,dict(p,y=[0,0]))['status'],'feasible')
        with self.assertRaises(ValueError):verify_lp(m,dict(p,y=[1,1]))
        with self.assertRaises(ValueError):verify_lp(m,dict(p,x=[0,0]))
    def test_random(self):
        rng=random.Random(13)
        for _ in range(60):
            a,b,c=[rng.randint(-5,5) for _ in range(3)]
            for sense in ['minimize','maximize']:
                m=Model(f'var x in -2..2\nvar y in -1..3\nrequire x-y <= {c}\n{sense} {a}*x*y+{b}*x-y')
                vals=[a*x*y+b*x-y for x,y in product(range(-2,3),range(-1,4)) if x-y<=c]
                opt=(min if sense=='minimize' else max)(vals)
                for budget in [0,8,'full']:
                    plan=dict(policy('fast'),budget=budget,order=rng.choice(['low','high','bound']))
                    cert,_=solve(m,plan)
                    r=verify(m,cert)
                    if budget=='full':self.assertEqual((r['lower'],r['upper']),(opt,opt))
                    if r['lower'] is not None:self.assertLessEqual(r['lower'],opt)
                    if r['upper'] is not None:self.assertGreaterEqual(r['upper'],opt)

if __name__=='__main__':unittest.main()
