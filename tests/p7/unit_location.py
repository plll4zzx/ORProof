"""Proof for the unit-demand embedding and concrete source-format assignments."""
from formal import kernel, vector
from core.math import identity
from tests.p7.evidence import require
from tests.p7.facility import parse
from tests.p7.flow_proof import LIBRARY, term
from tests.p7.shipping import model


def generate(data,decisions):
    require(type(decisions) is dict and decisions,"/points","empty decision set")
    instance = parse(data.numeric())
    body,library,_ = vector._library([LIBRARY,LIBRARY.with_name("Ship.lean"),LIBRARY.with_name("Unit.lean")])
    unit,definition = model(instance)
    source = ["import ORProof.Audit",body,"open Flow Ship UnitLocation",
              "set_option maxHeartbeats 16000000","set_option maxRecDepth 24000",definition]
    names = ["UnitLocation.forward","UnitLocation.reverse","UnitLocation.transfer","UnitLocation.check"]
    seen,claims = {},{}
    for policy,point in decisions.items():
        value = data.value(point)
        checked = instance.evaluate(point)
        require(checked.feasible and checked.objective==value,"/value","CAP and source decision differ")
        digest = identity("point",point)
        if digest not in seen:
            m,n = data.shape
            picked = [point["ship"][j*m:(j+1)*m].index(1) for j in range(n)]
            active = ",".join("true" if b else "false" for b in point["active"])
            i = len(seen)
            seen[digest] = f"verified{i}"
            source += [f"def opens{i} : UnitLocation.Open := fun i => ([{active}] : List Bool)[i]?.getD false",
                       f"def assignment{i} : Pick := fun j => ({term(picked)} : List Nat)[j]?.getD 0",
                       f"theorem verified{i} : Claim original opens{i} assignment{i} {unit*value} :=",
                       "  UnitLocation.check _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)"]
            names.append(seen[digest])
        claims[policy] = dict(theorem=seen[digest],point=digest,value=value)
    source.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    scope = dict(instance=instance.id,unit=unit,claims=claims,library=library)
    return "\n".join(source)+"\n",names,scope


def certify(data,decisions):
    source,names,scope = generate(data,decisions)
    version = kernel.build(kernel.ROOT)
    status,deps,log = kernel.check_module(kernel.ROOT,source,names)
    require(status=="accepted","/lean",status+": "+log[:1200])
    return dict(scope=scope,target=kernel.digest(source),toolchain=version,axioms=deps,
                embedding=status,assignment=status,global_lower="external_premise")
