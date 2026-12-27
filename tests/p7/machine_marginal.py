"""Developer candidate for unit demands. Charge cost per currently unmet row."""
import argparse
from pathlib import Path

from tests.p7 import machine_transition as transition
from tests.p7.machine_capacity import stress
from tests.p7.machine_overlap import STAR, witness, trial

SOURCE = """program v1
algorithm MarginalCoverage() implements host
  state v = fill(n, 0)
  state slack = b
  state r = 0
  state h = 0
  state i = 0
  state seen = 0
  state best = 0
  state ok = 0
  state row = 0
  state first = 0
  state gain = 0
  state bestgain = 0
  state gap = bias - bias
  state low = bias
  state nextcost = bias
  while h + n + n < m invariant h + n + n <= m decreases m - h
    if b[h] < 0
      update seen = 0, i = 0
      while i < n invariant i <= n decreases n - i
        if a[h * n + i] < 0
          if seen == 0
            update low = cost[i], seen = 1
          else
            if cost[i] < low
              update nextcost = low, low = cost[i]
            else
              if seen == 1 or cost[i] < nextcost
                update nextcost = cost[i]
            update seen = 2
        update i = i + 1
      if seen == 2 and gap < nextcost - low
        update gap = nextcost - low, first = h
    update h = h + 1
  while row + n + n < m invariant row + n + n <= m decreases m - row
    update r = row
    if row == 0
      update r = first
    if row == first
      update r = 0
    if slack[r] < 0
      update i = 0, seen = 0
      while i < n invariant i <= n decreases n - i
        if a[r * n + i] < 0
          update ok = 1, h = 0, gain = 0
          while h + n + n < m invariant h + n + n <= m decreases m - h
            if 0 <= b[h] and slack[h] < a[h * n + i]
              update ok = 0
            if slack[h] < 0 and a[h * n + i] < 0
              update gain = gain + 1
            update h = h + 1
          if ok == 1 and v[i] == 0
            if seen == 0 or cost[i] * bestgain < cost[best] * gain
              update seen = 1, best = i, bestgain = gain
        update i = i + 1
      if seen == 1 and v[best] == 0
        update v[best] = 1, h = 0
        while h + n + n < m invariant h + n + n <= m decreases m - h
          update slack[h] = slack[h] - a[h * n + best]
          update h = h + 1
    update row = row + 1
  return x = v
"""


def split():
    # Separate public proof proposal. If a=0, each leaf must be selected.
    # Otherwise the center alone costs at least two.
    part = dict(form=[[1,2],[2,1],[3,1],[4,1]],bound=2,split=[[1,1]])
    left = dict(witness([[0,1],[1,1],[2,1]],3),multiplier=1)
    right = dict(witness([[5,1],[7,1],[9,1]],2),multiplier=2)
    return dict(source=SOURCE,parts=[part],witnesses=dict(
        part0Left=left,part0Right=right,globalBound=witness([],2,[1])))


def changes():
    # Earlier requests from the public overlap and capacity experiments.
    yield ("shared","overlap/shared","e830270bf16767c271c6d5f7190c0adf8f1b90c6c06aad64bc5d932ef1042f42",
           split(),"Rank by cost per unmet row and skip already satisfied rows.")
    _,_,proposal = next(t for t in stress() if t[0]=="left")
    yield ("assignment","capacity/left/0","2172717d838a5e1dcbaa78012c36e0ba104aa2f91ed0dd7e21dec7023842bf45",
           dict(proposal,source=SOURCE),"Transfer unchanged to capacity-constrained demands.")


def run(previous,out):
    out.mkdir(parents=True,exist_ok=False)
    rows = []
    for label,folder,pin,proposal,reason in changes():
        case = out/label
        case.mkdir()
        trial.write(case/"design.json",trial.encoded(dict(parent=pin,reason=reason,origin="developer")))
        trial.write(case/"proposal.json",trial.encoded(proposal))
        r = transition.audit(previous/folder/"initial",pin,proposal,case/"initial")
        print(label,r["request"],r["status"],r["upper"],r.get("first_failure"),flush=True)
        replay = transition.cold(case/"initial",r["request"],case/"cold")
        rows.append(dict(label=label,parent=pin,request=r["request"],status=r["status"],
                         before=r["exchange"]["before"],upper=r["upper"],lower=r["lower"],
                         seconds=r["seconds"]+replay["seconds"]))
    trial.write(out/"summary.json",trial.encoded(rows))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("out",type=Path)
    args = cli.parse_args()
    run(args.previous,args.out)
