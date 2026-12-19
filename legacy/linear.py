"""Exact primal/dual certificates for min c.x, A.x >= b, x>=0."""
from fractions import Fraction

def check(ok, reason):
    if not ok: raise ValueError(reason)

def vector(row,n):
    check(type(row) is list and len(row)==n,'wrong vector length')
    check(all(type(z) in (str,int) for z in row),'use integers or rational strings')
    return [Fraction(z) for z in row]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def verify_lp(model,proof):
    check(type(model) is dict and set(model)=={'A','b','c'},'expected A,b,c')
    check(type(proof) is dict and set(proof)=={'x','y'},'expected x,y')
    n,m=len(model['c']),len(model['b'])
    check(n and m and type(model['A']) is list and len(model['A'])==m,'wrong LP dimensions')
    A=[vector(row,n) for row in model['A']]
    b,c=vector(model['b'],m),vector(model['c'],n)
    x,y=vector(proof['x'],n),vector(proof['y'],m)
    check(min(x+y)>=0,'nonnegative variables required')
    check(all(dot(row,x)>=rhs for row,rhs in zip(A,b)),'primal infeasible')
    check(all(dot(col,y)<=obj for col,obj in zip(zip(*A),c)),'dual infeasible')
    lower,upper=dot(y,b),dot(x,c)
    return {'status':'optimal' if lower==upper else 'feasible','lower':str(lower),
            'upper':str(upper),'point':list(map(str,x))}
