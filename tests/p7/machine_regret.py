"""Developer follow-up to the order ablation. No new mathematical checker.

Prioritize a row with the largest gap between the two cheapest eligible
columns, then use the same capacity rule. This heuristic assumes no general
guarantee. The output of each execution has to earn its own certificate.
"""
import argparse
from pathlib import Path

from tests.p7 import machine_capacity as exp, machine_trial as trial
from tests.p7.machine_review import control, read, require

SOURCE = """program v1
algorithm RegretFirst() implements host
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
    if b[r] < 0
      update i = 0, seen = 0
      while i < n invariant i <= n decreases n - i
        if a[r * n + i] < 0
          if seen == 0 or cost[i] < cost[best]
            update ok = 1, h = 0
            while h + n + n < m invariant h + n + n <= m decreases m - h
              if 0 <= b[h] and slack[h] < a[h * n + i] and v[i] == 0
                update ok = 0
              update h = h + 1
            if ok == 1
              update seen = 1, best = i
        update i = i + 1
      if seen == 1 and v[best] == 0
        update v[best] = 1, h = 0
        while h + n + n < m invariant h + n + n <= m decreases m - h
          update slack[h] = slack[h] - a[h * n + best]
          update h = h + 1
    update row = row + 1
  return x = v
"""


def revisions():
    for label,raw,ref in exp.stress():
        parent = None
        for previous in (exp.SCAN,exp.REVERSE):
            prior = dict(ref,source=previous)
            parent = trial.digest(dict(model=trial.packing.digest(raw),contract="optimal",
                                       protocol=trial.protocol(),submission=prior,parent=parent))
        yield label,raw,dict(ref,source=SOURCE),parent


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    for label,raw,proposal,parent in revisions():
        folder = out/label
        folder.mkdir()
        trial.write(folder/"design.json",trial.encoded(dict(origin="developer",parent=parent,
                 reason="Prioritize the largest replacement cost gap. Keep the model and proof unchanged.")))
        r = trial.audit(raw,proposal,folder/"initial",parent=parent)
        trial.cold(folder/"initial",folder/"cold",r["request"])
        print(label,r["status"],r["upper"],r["request"],flush=True)


def compare(root,out):
    from tests.p7.machine_capacity_review import inspect
    reviewed = inspect(root)
    results = []
    for label,raw,proposal,parent in revisions():
        before = [r for r in reviewed["revisions"] if r["label"]==label]
        require(len(before)==2 and before[-1]["request"]==parent,"wrong experiment parent")
        previous = read(root/label/"1"/"initial"/"request.json",parent)
        require(dict(previous["submission"],source=SOURCE)==proposal,"changed proof")
        pin = trial.digest(dict(model=previous["model"],contract="optimal",protocol=trial.protocol(),
                                submission=proposal,parent=parent))
        r = control(out/label,dict(arm="A",request=pin,value=3),raw,proposal,parent=parent)
        require(all(r["trace"]!=old["trace"] for old in before),"unchanged execution")
        costs = [old["upper"] for old in before]+[r["upper"]]
        seconds = sum(read(out/label/tag/"report.json")["seconds"] for tag in ("initial","cold"))
        points = [read(root/label/str(i)/"initial"/"execution.json")["output"]["point"]["x"]
                  for i in range(2)]
        points.append(read(out/label/"initial"/"execution.json")["output"]["point"]["x"])
        require(points[0]!=points[1] and points[2]==points[costs[:2].index(3)],"wrong decisions")
        results.append(dict(label=label,upper=costs,points=points,parent=parent,
                            request=pin,seconds=seconds))
    return results


if __name__=="__main__":
    import json
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    cli.add_argument("--compare",type=Path)
    args = cli.parse_args()
    if args.compare is None:
        run(args.out)
    else:
        print(json.dumps(compare(args.compare,args.out),indent=2))
