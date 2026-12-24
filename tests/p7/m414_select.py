"""Fit cost-sensitive policies on training traces only. No labels enter deployment."""
from hashlib import sha256
from random import Random

from tests.p7 import m411 as lab, m411_study as prior, m412_native as native
from tests.p7 import m413 as fold, m414_control as control
from tests.p7.research_matrix import check


def demands(seed, width, count, active, group, *, overlap=False):
    """Fixed demands with distractor rows. Overlapping windows are held out."""
    rng = Random(seed)
    task = prior.coupled(width)
    check(0<active<=count<=width and group>0,"invalid demand size")
    order = rng.sample(range(width),width)
    rows = []
    for i in range(count):
        indices = order[max(0,i-1) if overlap else i:i+1]
        coefficients = [int(j in indices) for j in range(width)]
        rows.append(dict(rule=f"r{i}",coefficients=coefficients,
                         rhs=rng.randint(7,180) if i<active else 10000,sense="ge" if i<active else "le"))
    rng.shuffle(rows)
    return dict(task,objective=rng.sample(range(1,width*3+1),width),
                scenarios=[dict(name=f"g{i}",rows=rows[i:i+group]) for i in range(0,count,group)])


def training():
    for raw in prior.m4_discovery.training():
        yield lab.m4_symbolic.parse(raw)[0]
    for group in (1,3,12):
        for active in (1,2,4,8,12):
            for j in range(2):
                yield demands(f"train/{group}/{active}/{j}",12,12,active,group)


def features(model):
    _,x,_ = lab.port(model,None,1,1000)
    frame = lab.ctl.feedback(model,x)
    rows = [r for s in model["scenarios"] for r in s["rows"]]
    return dict(groups=len(model["scenarios"]),rows=len(rows),initial_hits=sum(frame["hits"]),
                hit_percent=100*sum(frame["hits"])//len(rows),
                violated_groups=sum(h>0 for h in frame["hits"]),
                max_group=max(len(s["rows"]) for s in model["scenarios"]),
                max_hits=max(frame["hits"]),largest_gap=max(frame["gaps"]))


def candidates(models):
    plans = dict(abandon=dict(nested=False,lanes=1,offset=2,score=1,cap=0),
                 adopt=dict(nested=True,lanes=1,offset=1,score=1,cap=1))
    samples = []
    for model in models:
        _,x,_ = lab.port(model,None,1,1000)
        samples.extend(lab.ctl.feedback(fold.regroup(model,1),x)["gaps"])
    values = sorted(set(samples)-{0})
    check(len(values)>=3,"insufficient feedback")
    for divisions in (2,4):
        cuts = sorted({0,*[values[len(values)*i//divisions] for i in range(1,divisions)]})
        tree = control.grow(samples,cuts)
        for cap in (1,2,4,8):
            plans[f"modify{divisions}_{cap}"] = dict(plans["adopt"],cap=cap,score=["bands",tree])
    return plans


def measure(model,plan,engine,cache):
    groups = fold.regroup(model,plan["cap"])
    def serve(m,active,cmd,ms):
        key = plan["cap"],tuple(s["name"] for s in active or []),cmd
        if key not in cache:
            cache[key] = lab.port(m,active,cmd,ms)
        return cache[key]
    run = native.execute(groups,engine,serve=serve)
    native.reference(engine,run)
    invalid,value = lab.semantics.source_value(model,run["history"][-1]["point"])
    check(not invalid and value==run["history"][-1]["cost"],"bad training point")
    sizes = {s["name"]:len(s["rows"]) for s in groups["scenarios"]}
    return dict(calls=len(run["history"])-1,steps=run["steps"],cost=value,
                rows=sum(sizes[k] for h in run["history"] for k in h["active"]))


def work(result):
    return result["rows"]+result["calls"]


def learn(records, actions, depth=3, minimum=3):
    """Recursively minimize aggregate observed work, breaking ties by control steps."""
    def leaf(rows):
        def rank(k):
            obs = [r["trials"][k] for r in rows]
            return (sum("error" in o for o in obs),
                    sum(work(o) for o in obs if "error" not in o),
                    sum(o["steps"] for o in obs if "error" not in o))
        best = min(actions,key=rank)
        return dict(action=best,loss=list(rank(best)),support=len(rows))
    def fit(rows,remaining):
        base = leaf(rows)
        if not remaining:
            return base
        best = base["loss"]
        split = None
        for feature in sorted(rows[0]["features"]):
            for cut in sorted({r["features"][feature] for r in rows})[:-1]:
                left = [r for r in rows if r["features"][feature]<=cut]
                right = [r for r in rows if r["features"][feature]>cut]
                if min(len(left),len(right))<minimum:
                    continue
                total = [a+b for a,b in zip(leaf(left)["loss"],leaf(right)["loss"])]
                if total<best:
                    best = total
                    split = feature,cut,left,right
        if not split:
            return base
        key,cut,left,right = split
        return dict(feature=key,cut=cut,unsplit=base,
                    yes=fit(left,remaining-1),no=fit(right,remaining-1))
    return fit(records,depth)


def choose(tree, data):
    path = []
    while "feature" in tree:
        key = tree["feature"]
        side = "yes" if data[key]<=tree["cut"] else "no"
        path.append(dict(feature=key,value=data[key],cut=tree["cut"],branch=side))
        tree = tree[side]
    return dict(action=tree["action"],path=path,support=tree["support"])


def train():
    models = list(training())
    plans = candidates(models)
    engines = {k:native.Native(fold.program(p)) for k,p in plans.items()}
    records,seen = [],set()
    for model in models:
        family = lab.ctl.family(model)
        check(family not in seen,"duplicate family")
        seen.add(family)
        trials,cache = {},{}
        for key,plan in plans.items():
            try:
                trials[key] = measure(model,plan,engines[key],cache)
            except ValueError as err:
                trials[key] = dict(error=str(err))
        records.append(dict(input=sha256(lab.encode(model)).hexdigest(),family=family,
                            features=features(model),trials=trials))
    policy = learn(records,list(plans))
    return dict(plans=plans,records=records,policy=policy,
                guards={k:control.discover(p["score"][1]) for k,p in plans.items()
                        if control.bands(p["score"])})
