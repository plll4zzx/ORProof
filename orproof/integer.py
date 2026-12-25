"""Lower integer blocks to guarded v1 calls and specialize them from solver replies."""
from copy import deepcopy
import json
import subprocess
import sys

from core.math import Diagnostic, elaborate, identity, loads, require_kind
from core.program import lower, run
from core.wire import MODULE
from .cost import measured
from .language import render, substitute
from .containers import Collections as Base

CAPTURE = "ORProofCapture"


class Profile(Base):
    def __init__(self,text):
        super().__init__(text)
        self.blocks = []
        self.transcript = []
        self.visits = []
        self.levels = []
        self.mapping = {}
        self.has_integer = False

    def stmt(self,line,path,main):
        if line.token not in ("solve","model") or line.tokens[1:3]!=["integer","("]:
            return super().stmt(line,path,main)
        self.has_integer = True
        symbolic = line.take()=="model"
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
        rows,offset,project,lift = [],None,None,None
        while self.peek() and self.peek().indent>=indent:
            row = self.read(indent)
            op = row.take()
            args = row.args(row.expr)
            row.end()
            if op=="offset" and len(args)==1 and offset is None:
                offset = args[0]
            elif op=="lift" and args and lift is None:
                lift = args
            elif op=="project" and len(args)==len(names) and project is None:
                project = args
            elif op in ("ge","le","eq") and len(args)==len(names)+1:
                rows.append([op,*args])
            else:
                row.fail("ge/le/eq(coefficients..., rhs) or offset(value) or project/lift(expressions...)")
        return ["integer",dict(symbolic=symbolic,variables=names,direction=direction,objective=objective,
                               rows=rows,lift=lift,project=project,offset=0 if offset is None else offset,line=line.number)]

    def compile(self):
        spec,spans = super().compile()
        if not self.collections and not self.has_integer:
            return spec,spans
        if any(t.startswith(("ORProofData","ORProofMeta","ORProofArg","ORProofPick",CAPTURE))
               for line in self.lines for t in line.tokens):
            raise ValueError("reserved lowering name")
        mapped = {k:v for k,v in spans.items() if "/body/" not in k}
        solves = {}
        helpers = []
        terminal = [s[1] for s in spec["body"] if s[0]=="integer"]
        if terminal:
            self.prepare_recovery(terminal,spec["body"][-1])
            if len(self.levels)>1:
                tail = spec["body"][-len(self.levels)-1:-1]
                if any(stmt[0]!="integer" for stmt in tail):
                    raise ValueError("linked models must be consecutive before recovery")
                self.levels[-1]["parents"] = self.levels[:-1]

        def rewrite(seq,base,target):
            result = []
            for i,stmt in enumerate(seq):
                old,new = f"{base}/{i}",f"{target}/{len(result)}"
                if old in self.solves:
                    solves[new] = self.solves[old]
                for j in {"while":(4,),"if":(2,3),"choose":(5,)}.get(stmt[0],()):
                    if stmt[j]:
                        stmt[j] = rewrite(stmt[j],old+f"/{j}",new+f"/{j}")
                start = len(result)
                if stmt[0]=="group":
                    result.extend(stmt[1])
                elif stmt[0]=="integer":
                    block = stmt[1]
                    if block["symbolic"]:
                        if not any(block is t for t in self.levels[:-1]):
                            raise ValueError("model requires a linked leaf solve")
                        continue
                    if not any(block is t for t in terminal) and has_mapping(block):
                        raise ValueError("recovery links require main sequence")
                    site = len(self.blocks)
                    self.blocks.append(block)
                    emit_site(result,helpers,block,site)
                else:
                    result.append(stmt)
                for j in range(start,len(result)):
                    mapped[f"{target}/{j}"] = spans[old]
            return result

        spec["body"] = rewrite(spec["body"],"/body","/body")
        for i,proc in enumerate(spec["procedures"]):
            if self.solves and i==len(spec["procedures"])-1:
                break
            path = f"/procedures/{i}/body"
            proc["body"] = rewrite(proc["body"],path,path)
        self.solves = solves
        if self.blocks:
            helpers.append(helper(CAPTURE,["v"],[["return","v"]]))
            index = len(spec["procedures"])-int(bool(solves))
            spec["procedures"][index:index] = helpers
            if self.levels:
                self.leaf = next(i for i,b in enumerate(self.blocks) if b is self.levels[-1])
        MODULE.check(spec,"/source")
        return spec,mapped

    def prepare_recovery(self,terminal,last):
        if last[0]!="return":
            raise ValueError("integer blocks require final recovery")
        start = len(terminal)-1
        while start>=0 and terminal[start]["lift"] is not None:
            start -= 1
        if start<0 or any(has_mapping(b) for b in terminal[:start]):
            raise ValueError("project and offset belong to the final linked integer blocks")
        self.levels = terminal[start:]
        if self.levels[-1]["symbolic"] or any(not b["symbolic"] for b in self.levels[:-1]):
            raise ValueError("linked models require model declarations followed by one solve")
        self.mapping = dict(last[1])
        names = self.levels[0]["variables"]
        project = self.levels[0]["project"]
        if project is None:
            inverse = {v:k for k,v in self.mapping.items() if type(v) is str}
            if not all(n in inverse for n in names):
                raise ValueError("supply project(...) for nontrivial recovery")
            project = [inverse[n] for n in names]
        self.project = checked_terms(project,self.mapping)
        self.recovery = dict(zip(self.mapping,typed(self.mapping.values(),names)))
        for block in self.levels[1:]:
            if len(block["lift"])!=len(names) or block["project"] is None:
                raise ValueError("lift to every parent variable and project back")
            block["up"] = typed(block["lift"],block["variables"])
            block["down"] = typed(block["project"],names)
            projection = dict(zip(names,project,strict=True))
            project = [substitute(e,projection) for e in block["project"]]
            MODULE.check(project,"/project")
            names = block["variables"]
        self.leaf_project = checked_terms(project,self.mapping)
        # Compose from the leaf. Never evaluate a lift in the parent's scope.
        values = dict(zip(names,names))
        for parent,child in reversed(list(zip(self.levels,self.levels[1:]))):
            values = {n:substitute(e,values) for n,e in zip(parent["variables"],child["lift"])}
            MODULE.check(values,"/lift")
        last[1] = {k:substitute(e,values) for k,e in self.mapping.items()}
        MODULE.check(last[1],"/recovery")
        self.leaf_recovery = dict(zip(last[1],typed(last[1].values(),names),strict=True))


def checked_terms(exprs,names):
    result = []
    for expr in exprs:
        term = elaborate(expr,dict.fromkeys(names,"Int"),"/recovery")
        require_kind(term,("Nat","Int"))
        result.append(term)
    return result


def typed(exprs,names):
    variables = {n:f"z{i}" for i,n in enumerate(names)}
    return [render(term,variables) for term in checked_terms(exprs,names)]


def has_mapping(b):
    return b["project"] is not None or b["lift"] is not None or b["offset"]!=0


def helper(name,params,body):
    return dict(name=name,params=[[p,"Int"] for p in params],result="Int",
                requires=[],ensures=[],decreases=None,body=body)


def emit_site(body,helpers,block,site):
    args = []
    for j,expr in enumerate([site]+[x for x in expressions(block) if type(x) is not int]):
        name = f"ORProofArg{site}v{j}"
        body.append(["call",name,CAPTURE,[expr]])
        args.append(name)
    block.update(arity=len(args)-1,helpers=[])
    for j,dest in enumerate(block["variables"]):
        name = f"ORProofPick{site}v{j}"
        slot = name+"Result"
        block["helpers"].append(name)
        helpers.append(helper(name,args,[["assert",False],["return",0]]))
        body.extend([["call",slot,name,args],["call",dest,CAPTURE,[slot]]])


def expressions(m):
    yield from m["objective"]
    for _,*xs in m["rows"]:
        yield from xs
    yield m["offset"]
    for parent in m.get("parents",[]):
        yield from expressions(parent)


def concrete(block,values):
    it = iter(values)
    def arg(x):
        return x if type(x) is int else next(it)
    return dict(variables=block["variables"],direction=block["direction"],
                objective=[arg(x) for x in block["objective"]],
                rows=[[op,*(arg(x) for x in xs)] for op,*xs in block["rows"]],
                offset=arg(block["offset"]))


def exchange(request,solver):
    if solver:
        path = solver.resolve()
        command = [str(path)]
        if sys.platform=="win32" and path.suffix.lower()==".py":
            command = [sys.executable,"-I","-B",str(path)]
    else:
        command = [sys.executable,"-B","-m","orproof.solver"]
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
    procedures = {p["name"]:p for p in filled["procedures"]}
    guards = {b["helpers"][0]:i for i,b in enumerate(profile.blocks)}
    cache = {}
    history = []
    while True:
        program = measured("compile",lower,task.contract.problem,filled)
        result = measured("execution",run,program,task,instance,fuel=report["fuel"],limit=report["limit"])
        err = result.get("diagnostic",{})
        trace = result["trace"]
        last = trace[-1] if trace else {}
        seen = [e["value"] for e in trace if e["procedure"]==CAPTURE and "value" in e]
        if err and (err.get("code")!="E_ASSERT" or last.get("procedure") not in guards):
            raise Diagnostic(err["code"],err["path"],err["expected"],err["actual"])
        if seen[:len(history)]!=history:
            raise ValueError("inconsistent integer call prefix")
        # Decode complete calls (including cache hits) before the first unknown key.
        cursor = 0
        profile.visits.clear()
        while cursor<len(seen):
            site = seen[cursor]
            block = profile.blocks[site]
            end = cursor+1+block["arity"]
            params = seen[cursor+1:end]
            key = (site,tuple(params))
            if key not in cache:
                break
            index,point = cache[key]
            cursor = end+len(point)
            if seen[end:cursor]!=point:
                raise ValueError("inconsistent integer witness")
            profile.visits.append(index)
        if not err and cursor==len(seen):
            return filled
        if (not err or cursor==len(seen) or end!=len(seen)
                or site!=guards[last["procedure"]] or len(params)!=block["arity"]):
            raise ValueError("incomplete integer call")
        i = len(profile.transcript)
        if i>=report["request_limit"]:
            raise TimeoutError("integer request budget exhausted")
        values = iter(params)
        req = dict(schema="orproof.integer.v1",revision=report["revision"],site=site,
                   prefix=identity("integer.prefix",seen[:cursor]),timeout_ms=timeout_ms,
                   model=concrete(block,values))
        if "parents" in block:
            req["parents"] = [concrete(parent,values) for parent in block["parents"]]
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
        cache[key] = i,point
        history = seen+point
        for name,value in zip(block["helpers"],point,strict=True):
            proc = procedures[name]
            # Balance the guard so many coefficients do not consume linear AST depth.
            tests = [["==",arg,val] for (arg,_),val in zip(proc["params"],[site]+params,strict=True)]
            while len(tests)>1:
                tests = [["and",a,b] for a,b in zip(tests[::2],tests[1::2])] + (tests[-1:] if len(tests)%2 else [])
            test = tests[0]
            proc["body"].insert(-2,["if",test,[["return",value]],[]])
