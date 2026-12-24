"""Lower integer blocks to guarded v1 calls and specialize them from solver replies."""
from copy import deepcopy
import json
import subprocess
import sys

from core.math import Diagnostic, elaborate, identity, loads, require_kind
from core.program import lower, run
from core.wire import MODULE
from .cost import measured
from .language import Profile as Base, render

CAPTURE = "ORProofCapture"


class Profile(Base):
    def __init__(self,text):
        super().__init__(text)
        self.blocks = []
        self.transcript = []

    def stmt(self,line,path,main):
        if line.tokens[:3]!=["solve","integer","("]:
            return super().stmt(line,path,main)
        if not main or path.count("/")!=2:
            line.fail("integer block in the main sequence")
        line.take("solve")
        line.take("integer")
        names = line.args(line.name)
        if not names or len(names)!=len(set(names)):
            line.fail("distinct output variables")
        line.end()
        indent = self.nested(line)
        goal = self.read(indent)
        direction = goal.take()
        objective = goal.args(goal.expr)
        if direction not in ("minimize","maximize") or len(objective)!=len(names):
            goal.fail("one objective coefficient per variable")
        goal.end()
        rows,offset,project = [],None,None
        while self.peek() and self.peek().indent>=indent:
            row = self.read(indent)
            op = row.take()
            args = row.args(row.expr)
            row.end()
            if op=="offset" and len(args)==1 and offset is None:
                offset = args[0]
            elif op=="project" and len(args)==len(names) and project is None:
                project = args
            elif op in ("ge","le","eq") and len(args)==len(names)+1:
                rows.append([op,*args])
            else:
                row.fail("ge/le/eq(coefficients..., rhs) or offset(value) or project(expressions...)")
        return ["integer",dict(variables=names,direction=direction,objective=objective,
                               rows=rows,project=project,offset=0 if offset is None else offset,line=line.number)]

    def compile(self):
        spec,spans = super().compile()
        if not any(s[0]=="integer" for s in spec["body"]):
            return spec,spans
        tokens = {token for line in self.lines for token in line.tokens}
        if CAPTURE in tokens:
            raise ValueError("reserved integer capture name")
        # Keep an unsolved template non-executable. Each guard is released only
        # after the corresponding request has a checked witness.
        body = []
        mapped = {}
        changes = {}
        for i,stmt in enumerate(spec["body"]):
            old = f"/body/{i}"
            changes[old] = f"/body/{len(body)}"
            if stmt[0]!="integer":
                body.append(stmt)
                continue
            block = stmt[1]
            arity = 0
            for expr in expressions(block):
                if type(expr) is not int:
                    name = f"ORProofArg{len(body)}"
                    if name in tokens:
                        raise ValueError("reserved integer argument name")
                    arity += 1
                    body.append(["call",name,CAPTURE,[expr]])
            block.update(guard=len(body),arity=arity)
            self.blocks.append(block)
            body.append(["assert",False])
            for name in block["variables"]:
                body.append(["call",name,CAPTURE,[0]])
            for j in range(block["guard"]-arity,len(body)):
                mapped[f"/body/{j}"] = spans[old]
        def remap(k):
            head,sep,tail = k[6:].partition("/")
            return changes["/body/"+head]+sep+tail if k.startswith("/body/") else k
        mapped.update({remap(k):v for k,v in spans.items()})
        self.solves = {remap(k):v for k,v in self.solves.items()}
        spec["body"] = body
        spec["procedures"].insert(len(spec["procedures"])-int(bool(self.solves)),
            dict(name=CAPTURE,params=[["v","Int"]],result="Int",requires=[],ensures=[],
                 decreases=None,body=[["return","v"]]))
        if body[-1][0]!="return":
            raise ValueError("integer blocks require final recovery")
        self.mapping = body[-1][1]
        names = self.blocks[-1]["variables"]
        self.recovery = {}
        for key,expr in self.mapping.items():
            term = elaborate(expr,dict.fromkeys(names,"Int"),"/recover/"+key)
            require_kind(term,("Nat","Int"))
            self.recovery[key] = render(term,{n:f"z{i}" for i,n in enumerate(names)})
        if any(b["project"] is not None or b["offset"]!=0 for b in self.blocks[:-1]):
            raise ValueError("project and offset belong to the final integer block")
        project = self.blocks[-1]["project"]
        if project is None:
            inverse = {v:k for k,v in self.mapping.items() if type(v) is str}
            if not all(n in inverse for n in names):
                raise ValueError("supply project(...) for nontrivial recovery")
            project = [inverse[n] for n in names]
        self.project = []
        for expr in project:
            term = elaborate(expr,dict.fromkeys(self.mapping,"Int"),"/project")
            require_kind(term,("Nat","Int"))
            render(term,dict.fromkeys(self.mapping,"x"))
            self.project.append(term)
        MODULE.check(spec,"/source")
        return spec,mapped


def expressions(m):
    yield from m["objective"]
    for _,*xs in m["rows"]:
        yield from xs
    yield m["offset"]


def concrete(block,values):
    it = iter(values)
    def arg(x):
        return x if type(x) is int else next(it)
    return dict(variables=block["variables"],direction=block["direction"],
                objective=[arg(x) for x in block["objective"]],
                rows=[[op,*(arg(x) for x in xs)] for op,*xs in block["rows"]],
                offset=arg(block["offset"]))


def exchange(request,solver):
    command = [str(solver.resolve())] if solver else [sys.executable,"-B","-m","orproof.solver"]
    p = subprocess.run(command,input=json.dumps(request),text=True,capture_output=True,
                       timeout=request["timeout_ms"]/1000,check=True)
    return loads(p.stdout)


def decode(request,reply):
    if (type(reply) is not dict or reply.get("schema")!="orproof.reply.v1" or
            reply.get("request")!=request["id"] or type(reply.get("backend")) is not str):
        raise ValueError("invalid solver reply or request mismatch")
    status = reply.get("status")
    cert = reply.get("certificate")
    if type(cert) is not dict:
        raise ValueError("missing certificate")
    if status=="unknown":
        reason = str(cert.get("reason","unknown"))
        if reason in ("timeout","canceled"):
            raise TimeoutError(reason)
        raise ValueError("solver unknown: "+reason)
    if status=="infeasible" and cert=={"method":"omega"}:
        return
    def vector(x):
        return (type(x) is list and len(x)==len(request["model"]["variables"]) and
                all(type(i) is int for i in x))
    if vector(cert.get("point")):
        if status=="optimal" and type(cert.get("value")) is int:
            return
        if status=="unbounded" and vector(cert.get("ray")):
            return
    raise ValueError("missing or malformed integer witness")


def specialize(profile,spec,task,instance,report,out,solver,timeout_ms,audit):
    filled = deepcopy(spec)
    history = []
    for i,block in enumerate(profile.blocks):
        program = measured("compile",lower,task.contract.problem,filled)
        result = measured("execution",run,program,task,instance,fuel=report["fuel"],limit=report["limit"])
        err = result.get("diagnostic",{})
        trace = result["trace"]
        last = trace[-1] if trace else {}
        if (err.get("code")!="E_ASSERT" or last.get("procedure")!=spec["name"] or
                program.procedures[0].blocks[last["block"]].path!=f'/body/{block["guard"]}'):
            if err:
                raise Diagnostic(err["code"],err["path"],err["expected"],err["actual"])
            raise ValueError("integer block not reached")
        seen = [e["value"] for e in trace if e["procedure"]==CAPTURE and "value" in e]
        params = seen[len(history):]
        if seen[:len(history)]!=history or len(params)!=block["arity"]:
            raise ValueError("inconsistent integer call prefix")
        req = dict(schema="orproof.integer.v1",revision=report["revision"],site=i,
                   prefix=identity("integer.prefix",history),timeout_ms=timeout_ms,
                   model=concrete(block,params))
        req["id"] = identity("orproof.request.v1",req)
        entry = dict(request=req,parameters=params,line=block["line"],prefix_steps=len(trace))
        profile.transcript.append(entry)
        reply = measured("solver",exchange,req,solver)
        entry["reply"] = reply
        decode(req,reply)
        measured("proof",audit,entry,out,i)
        if reply["status"]!="optimal":
            raise ValueError("checked child "+reply["status"]+"; no parent solution")
        point = reply["certificate"]["point"]
        history.extend(params+point)
        guard = block["guard"]
        filled["body"][guard] = ["assert",True]
        for j,value in enumerate(point):
            filled["body"][guard+1+j][3] = [value]
    return filled
