"""Developer ablation, separate from all participant inputs and outcomes.

Use one program across families. Choose the cheapest negative coefficient
column for each negative RHS row. This deliberately ignores interactions:
a tie can overload another row. The known collision stays in the replay.
"""
import argparse
from pathlib import Path

from tests.p7.machine_transfer import study_cases, trial, variant


SOURCE = """program v1
algorithm RowMinimum() implements host
  state v = fill(n, 0)
  state r = 0
  state i = 0
  state seen = 0
  state best = 0
  while r + n + n < m invariant r + n + n <= m decreases m - r
    if b[r] < 0
      update i = 0, seen = 0
      while i < n invariant i <= n decreases n - i
        if a[r * n + i] < 0
          if seen == 0 or cost[i] < cost[best]
            update seen = 1, best = i
        update i = i + 1
      if seen == 1
        update v[best] = 1
    update r = r + 1
  return x = v
"""


def cases():
    for label,raw,ref in study_cases():
        n = trial.table(raw)["n"]
        model,prior = variant(raw,ref,[n-1,*range(n-1)])
        original = trial.digest(dict(model=trial.packing.digest(raw),contract="optimal",
                                     protocol=trial.protocol(),submission=ref,parent=None))
        parent = trial.digest(dict(model=trial.packing.digest(model),contract="optimal",
                                   protocol=trial.protocol(),submission=prior,parent=original))
        yield label,model,dict(prior,source=SOURCE),parent
        if label=="assignment1":
            # A targeted stress test. The first two columns tie at zero, but
            # use the same capacity. This is not another blind study case.
            collision,proposal = variant(raw,ref,[*range(n-3,n),*range(n-3)])
            yield "collision",collision,dict(proposal,source=SOURCE),None


def run(out):
    out.mkdir(parents=True,exist_ok=False)
    rows = []
    for label,model,submission,parent in cases():
        folder = out/label
        r = trial.audit(model,submission,folder/"initial",parent=parent)
        c = trial.cold(folder/"initial",folder/"cold",r["request"])
        rows.append(dict(label=label,request=r["request"],parent=parent,model=r["model"],
                         status=r["status"],failure=r.get("first_failure"),upper=r["upper"],
                         lower=r["lower"],seconds=r["seconds"]+c["seconds"]))
        print(label,r["status"],r["upper"],flush=True)
    trial.write(out/"rows.json",trial.encoded(rows))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    run(cli.parse_args().out)
