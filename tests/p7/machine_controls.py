"""Public test fixtures only. No reference material belongs in a C packet."""
from tests.test_p7_price_obligations import controls, witness


MINIMUM = """program v1
algorithm Pick() implements host
  state v = fill(n, 0)
  state best = 0
  state i = 1
  while i < n invariant i <= n decreases n - i
    if cost[i] < cost[best]
      update best = i
    update i = i + 1
  update v[best] = 1
  return x = v
"""
MATCH = """program v1
algorithm Match() implements host
  state v = fill(n, 0)
  if cost[0] + cost[3] <= cost[1] + cost[2]
    update v[0] = 1, v[3] = 1
  else
    update v[1] = 1, v[2] = 1
  return x = v
"""
OMIT = """program v1
algorithm Select() implements host
  state v = fill(n, 1)
  state best = 0
  state i = 1
  while i < n invariant i <= n decreases n - i
    if cost[best] < cost[i]
      update best = i
    update i = i + 1
  update v[best] = 0
  return x = v
"""


def selection(fees):
    lines = ["NAME selection","ROWS"," N fee"," E pick","COLUMNS"," start 'MARKER' 'INTORG'"]
    lines.extend(f" v{i} fee {c} pick 1" for i,c in enumerate(fees))
    lines.extend([" end 'MARKER' 'INTEND'","RHS"," r pick 1","BOUNDS"])
    lines.extend(f" UP u v{i} 1" for i in range(len(fees)))
    raw = ("\n".join(lines)+"\nENDATA\n").encode("ascii")
    z = min(fees)
    ids = [[1,z]]+[[2+2*i,c-z] for i,c in enumerate(fees) if c>z]
    return raw,dict(source=MINIMUM,parts=[],witnesses=dict(globalBound=witness(ids,z)))


def reprice(raw,fees):
    before,rest = raw.decode().split("\nCOLUMNS\n")
    cols,after = rest.split("\nRHS\n")
    result = []
    seen = set()
    for line in cols.splitlines():
        fields = line.split()
        key = fields[0]
        if "'MARKER'" not in fields and key not in seen:
            seen.add(key)
            result.append(f" {key} price {fees[len(seen)-1]}")
        if fields[1]=="price":
            fields = [key]+fields[3:]
        if len(fields)>1:
            result.append(" "+" ".join(fields))
    if len(seen)!=len(fees):
        raise ValueError("inconsistent pricing fixture")
    return (before+"\nCOLUMNS\n"+"\n".join(result)+"\nRHS\n"+after+"\n").encode("ascii")


def public_cases():
    initial = list(controls())
    for (name,raw,_,p,w),src in zip(initial,(MINIMUM,MATCH,OMIT),strict=True):
        yield name+"1",raw,dict(source=src,parts=p["parts"],witnesses=w)
    for i,fees in enumerate(([4,3,1],[2,6,5,2]),2):
        yield "choose"+str(i),*selection(fees)
    for i,(fees,first,second) in enumerate([([1,4,6,2,3,6,0],1,2),([5,2,1,6,3,3,0],1,2)],2):
        base = [first,second,first,second,first,second,0]
        ids = [[1,first],[3,second]]+[[8+2*j,c-base[j]] for j,c in enumerate(fees) if c>base[j]]
        yield "assignment"+str(i),reprice(initial[1][1],fees),dict(
            source=MATCH,parts=[],witnesses=dict(globalBound=witness(ids,first+second)))
    for i,(fees,base) in enumerate([([2,7,2],2),([4,1,1],1)],2):
        _,raw,_,p,w = initial[2]
        ids = [[3+2*j,c-base] for j,c in enumerate(fees) if c>base]
        yield "cover"+str(i),reprice(raw,fees),dict(source=OMIT,parts=p["parts"],
            witnesses=dict(part0=w["part0"],globalBound=witness(ids,2*base,[base])))


def study_cases():
    """The worked two-variable example in §1.16.3 is for calibration only."""
    for label,raw,ref in public_cases():
        if label!="choose1":
            yield label,raw,ref
    yield "choose4",*selection([6,5,7,3,8])
