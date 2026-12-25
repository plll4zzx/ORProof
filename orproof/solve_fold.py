"""Execute bounded integer decisions over typed states, auditing every prefix."""
import re

from core.math import identity
from core.wire import MODULE, limit
from formal import expected, kernel
from . import integer, objects, transfer
from .cost import measured


def decide(report, solver, out, site, position, state, item, bounds, prefix):
    if not bounds or min(bounds)<0:
        raise ValueError("maximizeBelow requires nonempty nonnegative integer bounds")
    if 0 in bounds:
        return 0, None
    index = len(report["children"])
    if index>=report["request_limit"]:
        raise TimeoutError("integer request budget exhausted")
    model = dict(variables=["x"],direction="maximize",objective=[1],offset=0,
                 rows=[["ge",1,0],*(["le",1,b] for b in bounds)])
    request = dict(schema="orproof.integer.v1",revision=report["revision"],site=site["line"],
                   prefix=prefix,position=position,state=state,item=item,model=model,
                   timeout_ms=report["timeout_ms"],request_limit=report["request_limit"])
    request["id"] = identity("orproof.request.v1",request)
    entry = dict(request=request,line=site["line"],parameters=bounds,prefix_steps=position)
    report["children"].append(entry)
    reply = measured("solver",integer.exchange,request,solver)
    entry["reply"] = reply
    integer.decode(request,reply)
    if reply["status"]!="optimal":
        raise ValueError("unexpected solver status "+reply["status"])
    measured("proof",transfer.audit,entry,out,index)
    return reply["certificate"]["point"][0], index


def execute(profile, code, names, out, report, solver):
    fold = profile.fold
    rows = profile.declarations
    site = rows[fold["index"]]
    items = profile.external[fold["items"]]
    state_type,item_type = fold["state"],fold["item"]
    state_schema = objects.shape(rows,state_type)
    item_schema = objects.shape(rows,item_type)
    bound_schema = objects.shape(rows,"(List Int)")
    bounds,step,ref = fold["bounds"],fold["step"],fold["ref"]
    report.update(fold_modules={},prefixes=[])

    def audit(label, source, goals):
        limit("/fold","bytes",MODULE.size,len(source.encode()))
        name = label+".lean"
        (out/name).write_text(source,encoding="utf8")
        report["fold_modules"][name] = kernel.digest(source)
        status,_,log = kernel.audited_module(kernel.ROOT,source,goals)
        (out/(label+".log")).write_text(log,encoding="utf8")
        if status!="accepted":
            raise ValueError(label+" failed Lean audit")
        return log

    # Check the two callback signatures even on empty or entirely skipped inputs.
    base = (code+f"\ndef caps : {state_type} → {item_type} → List Int := {bounds}\n"
            f"def advance : {state_type} → {item_type} → Int → {state_type} := {step}\n")
    prefix = identity("fold.start",report["revision"])
    expr = reference = fold["initial"]
    pending = None
    for i in range(len(items)+1):
        final = i==len(items)
        probe = base+f"def current : {state_type} := {expr}\n"
        values = [("state",state_schema,state_type,"current")]
        if not final:
            item = objects.literal(item_schema,items[i],f"/data/{fold['items']}/{i}")
            probe += f"def argument : {item_type} := {item}\n"
            values.append(("bounds",bound_schema,"(List Int)","(caps current argument)"))
        commands = "".join(f'#eval IO.println ("FOLD_{key}=" ++ {objects.render(schema,term)})\n'
                           for key,schema,_,term in values)
        log = measured("execution",audit,f"Probe{i}",probe+commands,names)
        host = expected.Expectations()
        claims = []
        decoded = {}

        def prove(name,statement):
            claims.append(f"theorem {name} : {statement} := by rfl\nrun_cmd ORProof.audit `{name}\n")
            host.theorem(name,statement)

        for key,schema,signature,term in values:
            matches = re.findall(rf"^FOLD_{key}=([^\r\n]+)",log,re.M)
            if len(matches)!=1:
                raise ValueError("missing or duplicate fold observation")
            path = f"/fold/{i}/{key}"
            value = MODULE.parse(MODULE.text(matches[0].encode(),path),path)
            literal = objects.literal(schema,value,path)
            prove("checked_"+key,f"{term} = ({literal} : {signature})")
            decoded[key] = value
        prove("policyStep",f"current = ({reference} : {state_type})")
        prove("policyPrefix",f"current = List.foldl {ref} {fold['initial']} "
              f"(List.take {i} {fold['sequence']})")
        if not final:
            prove("inputAt",f"{fold['sequence']}[{i}]? = some argument")
        if final:
            prove("policyEnd",f"current = term{fold['index']}")
        audited = [*names,*host.goals,*("host_"+n for n in host.goals)]
        measured("proof",audit,f"Prefix{i}",probe+"".join(claims+host.body),audited)
        state = decoded["state"]
        if pending is not None:
            pending["after"] = state
            prefix = identity("fold.prefix",[prefix,pending])
            report["prefixes"].append(pending)
            report["visits"].append(pending["request"])
        report["last_checked_state"] = state
        if final:
            return
        limit("/fold","steps",report["fuel"],i+1)
        x,index = decide(report,solver,out,site,i,state,items[i],decoded["bounds"],prefix)
        pending = dict(position=i,before=state,item=items[i],bounds=decoded["bounds"],
                       request=index,decision=x)
        value = objects.literal(state_schema,state,"/state")
        args = f"({value} : {state_type}) ({item} : {item_type})"
        expr = f"advance {args} ({x})"
        reference = f"{ref} {args}"
