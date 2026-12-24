"""Untrusted JSON-lines integer optimizer. Only proposes witnesses for Lean."""
import json
import sys


def propose(request):
    import z3
    m = request["model"]
    x = [z3.Int(f"x{i}") for i in range(len(m["variables"]))]
    def dot(a, y):
        return sum(c*v for c,v in zip(a,y,strict=True))

    def constrain(solver, y, homogeneous=False):
        for op,*a,b in m["rows"]:
            v = dot(a,y)
            b = 0 if homogeneous else b
            solver.add({"le":v<=b,"eq":v==b,"ge":v>=b}[op])

    def point(model,y):
        return [model.eval(v,model_completion=True).as_long() for v in y]

    def reply(status,**cert):
        return dict(schema="orproof.reply.v1",request=request["id"],status=status,
                    certificate=cert,backend="z3-"+z3.get_version_string())

    opt = z3.Optimize()
    opt.set(timeout=request["timeout_ms"])
    constrain(opt,x)
    sign = 1 if m["direction"]=="minimize" else -1
    goal = sign*dot(m["objective"],x)
    handle = opt.minimize(goal)
    answer = opt.check()
    if answer==z3.unsat:
        return reply("infeasible",method="omega")
    if answer!=z3.sat:
        return reply("unknown",reason=opt.reason_unknown())
    base = point(opt.model(),x)
    if handle.lower_values()[0].as_long()==0:
        return reply("optimal",point=base,value=dot(m["objective"],base))
    ray = z3.Solver()
    ray.set(timeout=request["timeout_ms"])
    constrain(ray,x,True)
    ray.add(goal<0)
    if ray.check()!=z3.sat:
        return reply("unknown",reason=ray.reason_unknown())
    return reply("unbounded",point=base,ray=point(ray.model(),x))


if __name__=="__main__":
    print(json.dumps(propose(json.load(sys.stdin))))
