"""Developer controls on failed points and order-sensitive decisions.

These inputs, witness proposals and revisions are public. They must never
enter participant packets or be scored as independent research.
"""
import argparse
from pathlib import Path

from tests.p7 import machine_rows, machine_study as study, machine_trial as trial
from tests.p7.machine_controls import study_cases, reprice, witness


# Developer intervention: keep row capacities, and only charge a column once.
SCAN = """program v1
algorithm ResidualScan() implements host
  state v = fill(n, 0)
  state slack = b
  state r = 0
  state h = 0
  state i = 0
  state seen = 0
  state best = 0
  state ok = 0
  while r + n + n < m invariant r + n + n <= m decreases m - r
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
    update r = r + 1
  return x = v
"""
# Ablation of demand order alone. The order is fixed across both fee variants.
REVERSE = (SCAN.replace("b[r]","b[m - n - n - r - 1]")
           .replace("a[r * n","a[(m - n - n - r - 1) * n"))


def faults():
    data = {name:(raw,ref) for name,raw,ref in study_cases()}
    choose,ref = data["choose2"]
    cover,_ = data["cover1"]
    for label,raw,bit in (("excess",choose,1),("deficit",choose,0),("cover",cover,0)):
        source = ("program v1\nalgorithm Uniform() implements host\n"
                  f"  state v = fill(n, {bit})\n  return x = v\n")
        yield label,raw,dict(source=source,parts=[],witnesses={})
    yield "upper",choose.replace(b"UP u v2 1",b"UP u v2 0"),ref
    yield "lower",choose.replace(b"UP u v0 1",b"FX u v0 1"),ref
    _,raw,proposal,_ = next(t for t in machine_rows.cases() if t[0]=="collision")
    yield "capacity",raw,proposal


def stress():
    _,raw,_ = next(t for t in study_cases() if t[0]=="assignment1")
    # In both versions the price proposal is the same: 2 on each demand,
    # 1 on the shared capacity. Remap only the nonnegative bound multipliers.
    for name,fees in (("left",[1,1,2,6,4,5,0]),("right",[1,1,5,2,6,4,0])):
        ids = [[1,2],[3,2],[4,1]]+[[8+2*j,c-2] for j,c in enumerate(fees) if c>2]
        yield name,reprice(raw,fees),dict(source=SCAN,parts=[],
                                         witnesses=dict(globalBound=witness(ids,3)))


def proposals():
    for label,raw,ref in faults():
        yield label,raw,[(ref,"Reproduce a rejected point on the unchanged input.")]
    for label,raw,ref in stress():
        yield label,raw,[(ref,"Scan in declaration order while tracking residual capacities."),
                         (dict(ref,source=REVERSE),"Reverse demand order only on both fee variants.")]


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    rows = []
    for label,raw,steps in proposals():
        parent = None
        for i,(proposal,reason) in enumerate(steps):
            path = out/label/str(i)
            path.mkdir(parents=True)
            trial.write(path/"design.json",trial.encoded(dict(reason=reason,parent=parent,
                        source=trial.packing.digest(proposal["source"].encode()),origin="developer")))
            r = trial.audit(raw,proposal,path/"initial",parent=parent)
            c = trial.cold(path/"initial",path/"cold",r["request"])
            projections = {arm:study.project(r,arm) for arm in study.CONDITIONS}
            trial.write(path/"feedback.json",trial.encoded(projections))
            rows.append(dict(label=label,revision=i,request=r["request"],model=r["model"],
                             trace=r["trace"],parent=parent,status=r["status"],upper=r["upper"],
                             lower=r["lower"],seconds=r["seconds"]+c["seconds"]))
            print(label,i,r["status"],r["upper"],projections["detailed"].get("violation"),flush=True)
            if label=="capacity" and i==0:
                if projections["detailed"].get("violation",{}).get("side")!="L":
                    raise ValueError("no certified capacity feedback")
                steps.append((dict(proposal,source=SCAN),
                              "Observed a capacity excess. Track remaining capacity before selecting a new column."))
            parent = r["request"]
    trial.write(out/"summary.json",trial.encoded(rows))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    run(cli.parse_args().out)
