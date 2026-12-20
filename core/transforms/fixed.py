"""Generate and check an affine formulation of a frozen, bounded integer task."""
from hashlib import sha256
import json

from core import backends
from core.math import Diagnostic, fields, identity, loads
from core.semantics import inspect, lower, lower_witness, points, read, reify, source_value
from core.transforms import Chain, Transform, lift


def _check(ok, code, path, expected, actual):
    if not ok:
        raise Diagnostic(code, path, expected, actual)


def _dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def _apply(rows, x):
    return [_dot(r["coefficients"],x)+r["offset"] for r in rows]


def _sign(data):
    return 1 if data["direction"]=="minimize" else -1


def derive(raw, recipe):
    """x = decode(y). Substitute in every host row, retaining stable rule keys."""
    return _derive(read(raw), recipe, 12, read)


def derive_witness(ir, recipe):
    """Symbolic profile. The endpoints are checked without calling points()."""
    t = reify(ir)
    _check(t["guarantee"] == "feasible", "E_SCOPE", "/guarantee", "feasible", t["guarantee"])
    return _derive(t, recipe, 64, lower_witness)


def _derive(t, recipe, limit, validate_target):
    _check(type(recipe) is bytes and recipe.isascii() and len(recipe)<=65536,
           "E_FORMAT", "/map", "ASCII JSON up to 64 KiB", "unsupported")
    p = loads(recipe.decode("ascii"))
    fields(p,"/map",("schema","variables","encode","decode","dropped","direction","scale","offset","unit"))
    _check(p["schema"]=="orproof.fixed-map.v1","E_SCHEMA","/map/schema","orproof.fixed-map.v1",p["schema"])
    _check(type(p["variables"]) is list and 1<=len(p["variables"])<=limit,
           "E_DIMENSION","/map/variables",f"1..{limit} target axes",p["variables"])
    m,n = len(t["variables"]),len(p["variables"])
    for key, height, width in [("encode",n,m),("decode",m,n)]:
        rows = p[key]
        path = "/map/"+key
        _check(type(rows) is list and len(rows)==height,"E_DIMENSION",path,height,rows)
        for i,r in enumerate(rows):
            fields(r,f"{path}/{i}",("coefficients","offset"))
            c = r["coefficients"]
            _check(type(c) is list and len(c)==width and
                   all(type(v) is int and abs(v)<=10**12 for v in [*c,r["offset"]]),
                   "E_MAP",f"{path}/{i}",f"{width} integer columns and an integer offset",r)
    keys = [(s["name"],r["rule"]) for s in t["scenarios"] for r in s["rows"]]
    drops = p["dropped"]
    _check(type(drops) is list and len(drops)<=len(keys) and
           all(type(k) is list and len(k)==2 and all(type(v) is str for v in k) for k in drops),
           "E_SCOPE","/map/dropped","scenario, rule pairs",drops)
    omitted = set(map(tuple,drops))
    _check(len(omitted)==len(drops) and omitted < set(keys),
           "E_SCOPE","/map/dropped","unique known keys, at least one row retained",drops)
    origin = [r["offset"] for r in p["decode"]]
    columns = list(zip(*(r["coefficients"] for r in p["decode"])))

    def pull(c):
        return [_dot(c,column) for column in columns]

    scale = p["scale"]
    _check(type(scale) is int and 1<=scale<=10**12,"E_SIGN","/map/scale","positive integer",scale)
    offset = _sign(t)*(t["constant"]+_dot(t["objective"],origin))
    _check(type(p["offset"]) is int and p["offset"]==offset,"E_COST","/map/offset",offset,p["offset"])
    cost = pull(t["objective"])
    _check(all(c%scale==0 for c in cost),"E_COST","/map/scale","exact integer division",cost)
    scenarios, trace = [], []
    for i,s in enumerate(t["scenarios"]):
        rows = []
        for j,r in enumerate(s["rows"]):
            key = (s["name"],r["rule"])
            keep = key not in omitted
            trace.append(dict(scenario=key[0], rule=key[1], source=f"/scenarios/{i}/rows/{j}",
                              target=f"/scenarios/{len(scenarios)}/rows/{len(rows)}" if keep else None,
                              treatment="substitution" if keep else "relaxed"))
            if keep:
                rows.append(dict(r,coefficients=pull(r["coefficients"]),
                                 rhs=r["rhs"]-_dot(r["coefficients"],origin)))
        if rows:
            scenarios.append(dict(name=s["name"],rows=rows))
    q = dict(t,variables=p["variables"],direction=p["direction"],unit=p["unit"],scenarios=scenarios,
             objective=[_sign(t)*_sign(p)*v//scale for v in cost],constant=0)
    target = json.dumps(q,separators=(",",":")).encode()
    validate_target(target)
    return p,target,trace


def _chain(src, dst, p):
    def equations(prefix,variables,outputs,rows):
        result = {}
        for name,row in zip(outputs,rows):
            term = row["offset"]
            for a,key in zip(row["coefficients"],variables):
                term = ["+",term,["*",a,prefix+key]]
            result[name] = term
        return result

    forward = equations("src_",src.order,dst.order,p["encode"])
    back = equations("dst_",dst.order,src.order,p["decode"])
    relation = True
    for k,v in back.items():
        relation = ["and",relation,["==","src_"+k,v]]
    cost = dict(scale=p["scale"],offset=p["offset"])
    spec = dict(source=dict(problem="source",unit=src.unit,box=None),
                target=dict(problem="target",unit=dst.unit,box=None),
                relation=relation, requires=[],input_map={}, forward=dict(map=forward,cost=cost),
                recovery=None if p["dropped"] else dict(map=back,cost=cost))
    return Chain((Transform.bind(src.instance,dst.instance.problem,spec),))


def _roundtrip(t, q, p):
    """Check the representation even on infeasible points and empty tasks."""
    for x in points(t):
        y = _apply(p["encode"],x)
        recovered = _apply(p["decode"],y)
        _check(recovered==list(x),"E_RELATION","/encode",list(x),dict(image=y,recovered=recovered))
        lhs = _sign(t)*(_dot(t["objective"],x)+t["constant"])
        rhs = p["scale"]*_sign(q)*(_dot(q["objective"],y)+q["constant"])+p["offset"]
        _check(lhs==rhs,"E_COST","/encode",lhs,rhs)


def _observe(dst, best, response):
    """Use a recovered solver witness only after an independent exact check."""
    raw = backends.solve(dst.instance,unit=dst.unit) if response is None else response
    audit = backends.audit(dst.instance,raw,unit=dst.unit)
    if best is None:
        _check(raw["status"]=="unsat" and audit["point"] is None,
               "E_BACKEND","/solver","no witness plus independently verified emptiness",audit)
    else:
        _check(audit["point"] is not None and audit["objective"]==best["value"],
               "E_BACKEND","/solver","verified attaining decision",audit)
        best = dict(point=[audit["point"][k] for k in dst.order],value=best["value"])
    return best, audit


def check(raw, recipe, *, candidate=None, goal="inspect", backend="finite", response=None, project=None,
          phase=None):
    """Replay the typed Transform before asking Lean to transfer any claim."""
    p, target, trace = derive(raw,recipe)
    t, q = read(raw),read(target)
    if candidate is not None:
        supplied = read(candidate)
        for k,value in q.items():
            _check(supplied[k]==value,"E_TRANSLATION","/target/"+k,value,supplied[k])
        target = candidate
    src, dst = lower(raw),lower(target)
    _roundtrip(t,q,p)
    chain = _chain(src,dst,p)
    _check(backend in ("finite","z3") and (backend=="z3" or response is None),
           "E_BACKEND","/backend","finite or z3",backend)
    _check(goal in ("inspect","optimal","feasible","lower","upper","infeasible"),
           "E_GOAL","/goal","host guarantee or bound",goal)
    if goal!="inspect":
        chain.obligations(goal)
    if phase:
        phase("prepare")
    direct = inspect(target,dst)
    best, observation = direct["best"],None
    if backend=="z3":
        best, observation = _observe(dst,best,response)
    if phase:
        phase("solve")
    evidence = dict(infeasible=best is None, loss=None,
                    point=dict(zip(dst.order,best["point"])) if best else None,
                    bound=best["value"] if best else None)
    result = lift(chain,evidence,goal=goal)
    if phase:
        phase("transfer")
    cold = inspect(raw,src)
    dual = "lower" if _sign(t)==1 else "upper"
    witness = cold["best"]
    projection = None
    if project is not None:
        result_at_point = src.instance.evaluate(project)
        _check(result_at_point.feasible,"E_FEASIBILITY","/project","original feasible decision",project)
        witness = dict(point=[project[k] for k in src.order],value=result_at_point.objective)
    if witness:
        image = _apply(p["encode"],witness["point"])
        failed, value = source_value(q,image)
        _check(not failed and best is not None and
               _sign(t)*result["bounds"][dual] <= _sign(t)*cold["best"]["value"],
               "E_BOUND","/cold","bound on original objective",witness)
        projection = dict(original=witness,image=image,target_cost=value)
    if not p["dropped"]:
        _check(result["objective"]==(cold["best"]["value"] if cold["best"] else None),
               "E_CONFLICT","/cold","same objective",result["objective"])
    rejected = None
    if p["dropped"] and best:
        decoded = _apply(p["decode"],best["point"])
        failed, value = source_value(t,decoded)
        outside = [v["name"] for v,x in zip(t["variables"],decoded) if not v["lo"]<=x<=v["hi"]]
        rejected = dict(code="E_TRANSFER",reason="missing_universal_recovery",attempt=decoded,
                        violated=failed,outside=outside,cost=value,claims_withheld=["feasible","optimal"])
    scope = dict(source=sha256(raw).hexdigest(),recipe=sha256(recipe).hexdigest(),
                 target=sha256(target).hexdigest(),host_ir=src.id,target_ir=dst.id,
                 contract=src.contract.id,transform=chain.id)
    return dict(schema="orproof.fixed-transfer.v1",scope=scope,goal=goal,backend=backend,
                kind="relaxation" if p["dropped"] else "exact",target=q,clauses=trace,
                projection_input=project,terminal=best,observation=observation,transfer=result,refused=rejected,
                reference=dict(points=cold["points"],feasible=cold["feasible"],projection=projection),
                release="withheld")
