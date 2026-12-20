"""B14 acceptance fixture: a projection for a fixed, no-purchase, two-shift decision."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path

from core.math import identity, load
from core.semantics import inspect, lower, read, require, source_value
from library.allocation.data import snapshot
from library.allocation.model import original

ROOT = Path(__file__).resolve().parents[2]
TASK = ROOT/"examples/production/task.json"
CAPACITIES = {"A":[3,3], "B":[2,4], "C":[3,4]}


def project(names, *, path=TASK):
    """The three variables give the first shift. The second receives the complements."""
    require(names and len(set(names))==len(names) and set(names)<=CAPACITIES.keys(),
            "/cases","nonempty distinct A/B/C",names)
    spec = load(path)
    require(spec["orders"]==["H","B","C"] and spec["demand"]==[2,2,2] and
            spec["buckets"]==["N1","N2","X1","X2"] and spec["shifts"]==[1,2,1,2] and
            spec["deadlines"]==[1,2,2] and spec["locked"]==[[1,0,0,0],[0]*4,[0]*4],
            "/rules","confirmed B14 axes, demand, deadlines and locks","changed")
    rules = spec["rules"]
    require(set(rules)=={f"BR0{i}" for i in range(1,7)} and rules["BR06"]["hardness"]=="objective" and
            all(rules[f"BR0{i}"]["hardness"]=="hard" for i in range(1,6)),
            "/rules","BR01–BR05 hard and BR06 objective","incomplete")
    scenarios = []
    for name in names:
        cap = CAPACITIES[name]
        scenarios.append(dict(name=name,rows=[
            dict(rule="BR02_first", coefficients=[1,1,1],sense="le",rhs=cap[0]),
            dict(rule="BR02_second",coefficients=[1,1,1],sense="ge",rhs=6-cap[1]),
            dict(rule="BR03",coefficients=[1,0,0],sense="ge",rhs=2),
            dict(rule="BR04",coefficients=[1,0,0],sense="ge",rhs=1)]))
    raw = json.dumps(dict(schema="orproof.fixed.v1",unit="piece",quantifier="fixed_all",
                          coverage="complete",guarantee="feasible",
                          variables=[dict(name=k,lo=0,hi=2) for k in spec["orders"]],
                          scenarios=scenarios,direction="minimize",objective=[0]*3,constant=0),
                     separators=(",",":")).encode()
    return raw


def recover(p):
    return tuple(v for x in p for v in (x,2-x,0,0))


def crosscheck(names, raw, *, path=TASK):
    """Exhaust the original delivery domain independently of the reduced box."""
    spec, reduced = load(path), read(raw)
    require([s["name"] for s in reduced["scenarios"]]==list(names),"/cases",names,"scope")
    rows = [r for r in product(range(3), repeat=4) if sum(r)==2]
    sets, snapshots = {}, {}
    for name, scenario in zip(names,reduced["scenarios"]):
        fixture = deepcopy(spec)
        fixture["scenarios"][name] = dict(spec["scenarios"]["base"], capacity=CAPACITIES[name]+[0,0])
        snap = snapshot(fixture,name)
        snapshots[name] = snap.id
        root = original(snap)
        sets[name] = set()
        for assignment in product(rows, repeat=3):
            point = sum(assignment, ())
            actual = root.evaluate({"x":point})
            first = point[::4]
            expected = point==recover(first) and not source_value(dict(reduced,scenarios=[scenario]),first)[0]
            require(expected==actual["feasible"], "/projection/"+name, expected, actual)
            if expected:
                sets[name].add(point)
    common = set.intersection(*sets.values())
    result = inspect(raw,lower(raw))
    require(result["feasible"]==len(common),"/common","identical decision across scenarios",len(common))
    best = result["best"]
    if best:
        require(recover(best["point"]) in common,"/recovery","common witness",best)
    return dict(quantifier="exists_fixed_forall", snapshots=snapshots, input=identity("B14",spec),
                original_points=len(rows)**3, individual={k:len(s) for k,s in sets.items()},
                common=len(common), point=list(recover(best["point"])) if best else None,
                projection="python_exhaustive", release="withheld")
