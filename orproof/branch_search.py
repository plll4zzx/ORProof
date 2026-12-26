"""Local public E6 pilot. Z3 proposes. Only fresh Lean audits can certify."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
from subprocess import TimeoutExpired
from time import perf_counter

from . import blocks, branch_bytes, packing

GROUPS = ("solver","result","terminal","feedback","reuse")


def encode(obj):
    return (json.dumps(obj,sort_keys=True,indent=2)+"\n").encode()


def dot(row,x):
    return sum(a*x[i] for i,a in row)


class Exhausted(Exception):
    pass


class Search:
    """Small integer models only. Shared call budget, including failed subtrees."""
    def __init__(self,raw,calls):
        import z3
        self.z = z3
        self.rows,self.cost,self.box = blocks.matrix(raw)
        self.calls,self.limit = 0,calls
        self.identity = packing.digest(raw)

    def check(self,s):
        if self.calls>=self.limit:
            raise Exhausted("call budget")
        self.calls += 1
        s.set(timeout=5000)
        status = s.check()
        if status==self.z.unknown:
            raise Exhausted("solver unknown")
        return status==self.z.sat

    def candidate(self):
        z = self.z
        x = [1]+[z.Int(f"x{i}") for i in range(len(self.box))]
        s = z.Optimize()
        for row in self.rows:
            s.add(dot(row,x)<=0)
        s.minimize(dot(self.cost,x))
        if not self.check(s):
            return None
        m = s.model()
        return [1]+[m.eval(v,model_completion=True).as_long() for v in x[1:]]

    def leaf(self,rows,cost,target=None,*,fallback=False):
        # Nonnegative integer multipliers, with a small common denominator.
        z = self.z
        s = z.Optimize() if fallback else z.Solver()
        w = [z.Int(f"w{i}") for i in range(len(rows))]
        col = defaultdict(list)
        for v,row in zip(w,rows):
            s.add(v>=0,v<=64)
            for i,a in row:
                col[i].append(v*a)
        k = z.Int("scale")
        s.add(k>=1,k<=16)
        for i,a in cost:
            col[i].append(k*a)
        b = sum(col.pop(0,[]),z.IntVal(0))
        for terms in col.values():
            s.add(sum(terms)==0)
        if not cost:
            s.add(b>0)
        elif fallback:
            # A unit scale gives a cheap weaker bound when the gap persists.
            s.add(k==1)
            s.maximize(b)
        else:
            s.add(b>k*(target-1))
        if not self.check(s):
            return None,None
        m = s.model()
        num = lambda v: m.eval(v,model_completion=True).as_long()
        weights = [[i,num(v)] for i,v in enumerate(w) if num(v)]
        if not cost:
            return dict(weights=weights,contradiction=num(b)),None
        return dict(weights=weights,factor=num(k),numerator=num(b)),-(-num(b)//num(k))

    def prove_tree(self,rows,box,target,depth):
        proof,lower = self.leaf(rows,[] if target is None else self.cost,target)
        if (target is None and proof) or (lower is not None and lower>=target):
            return proof
        if depth<=0:
            return None
        if target is not None:
            empty,_ = self.leaf(rows,[])
            if empty:
                return empty
        for i,(lo,hi) in enumerate(box,1):
            if lo>=hi:
                continue
            mid = (lo+hi)//2
            def child(a,b,row):
                narrowed = box[:i-1]+[(a,b)]+box[i:]
                return self.prove_tree([row]+rows,narrowed,target,depth-1)
            left = child(lo,mid,[(0,-mid),(i,1)])
            if left:
                right = child(mid+1,hi,[(0,mid+1),(i,-1)])
                if right:
                    return dict(split=[[i,1]],at=mid,left=left,right=right)
        return None

    def propose(self,x,feedback,components):
        target = None if x is None else dot(self.cost,x)
        result = dict(model_sha256=self.identity)
        if feedback is None:
            proof,lo = self.leaf(self.rows,[] if target is None else self.cost,target)
            if not proof and target is not None:
                proof,lo = self.leaf(self.rows,self.cost,fallback=True)
            if "split" in components and (not proof or lo!=target):
                # An available certified split template permits immediate refinement.
                tree = self.prove_tree(self.rows,self.box,target,1)
                if tree:
                    proof,lo = tree,target
        else:
            lo = target
            proof = self.prove_tree(self.rows,self.box,target,feedback["depth"])
        if not proof:
            return None
        if x is not None:
            result.update(point=x[1:],value=target,bound=lo)
        return dict(result,tree=proof)


def evaluate(raw,candidate,out):
    """The checker receives no treatment label, solver state or reference answer."""
    return branch_bytes.prove(raw,candidate,out)


def run(raw,out,group="feedback",calls=40,rounds=3,agent=None):
    if group not in GROUPS or min(calls,rounds)<1:
        raise ValueError("unknown treatment or invalid budget")
    start = perf_counter()
    out.mkdir(parents=True,exist_ok=False)
    (out/"input.mps").write_bytes(raw)
    search = Search(raw,calls)
    history = []
    def save(reason):
        report = dict(model=search.identity,group=group,rounds=rounds,call_limit=calls,
                      calls=search.calls,seconds=perf_counter()-start,history=history,
                      status=reason,solver=search.z.get_version_string(),independent=False,
                      policy="local" if agent is None else "callback")
        (out/"report.json").write_bytes(encode(report))
        return report
    try:
        x = search.candidate()
        (out/"candidate.json").write_bytes(encode(x))
        feedback = None
        for i in range(rounds):
            step = out/str(i)
            step.mkdir()
            request = dict(model_sha256=search.identity,point=x,feedback=feedback,
                           components=["split","empty","prune"] if group=="reuse" else [])
            if group!="solver" and x is not None:
                request.update(feasible=all(dot(r,x)<=0 for r in search.rows),value=dot(search.cost,x))
            (step/"request.json").write_bytes(encode(request))
            revision = dict(index=i,parent=history[-1]["id"] if history else None,
                            request=packing.digest(encode(request)))
            proposal = (agent(raw,json.loads(encode(request))) if agent is not None else
                        search.propose(x,feedback,request["components"]))
            data = encode(proposal)
            (step/"proposal.json").write_bytes(data)
            revision["proposal"] = packing.digest(data)
            revision["id"] = packing.digest(encode(revision))
            history.append(revision)
            if proposal is None:
                revision.update(status="missing_proof")
            else:
                try:
                    report = evaluate(raw,data,step/"check")
                except (ValueError,TypeError,KeyError) as exc:
                    revision.update(status="invalid",error=str(exc))
                else:
                    revision.update(status=report["status"],audit=report["audit"])
                    if report["status"]=="kernel_bounds":
                        revision.update(lower=report["lower"],upper=report["upper"])
            status = revision["status"]
            if group in ("terminal","feedback","reuse"):
                (step/"feedback.json").write_bytes(encode(revision))
            save(status)
            if status in ("kernel_optimal","kernel_infeasible"):
                return save(status)
            if group not in ("feedback","reuse"):
                return save(status)
            feedback = dict(revision,depth=i+1)
        return save("round_limit")
    except (Exhausted,TimeoutExpired) as exc:
        return save("timeout" if isinstance(exc,TimeoutExpired) else str(exc))


def replay(folder,out):
    """Recheck task and revision bindings before rebuilding the final proof."""
    report = json.loads((folder/"report.json").read_bytes(),object_pairs_hook=packing.unique)
    raw = (folder/"input.mps").read_bytes()
    if packing.digest(raw)!=report["model"] or not report["history"]:
        raise ValueError("no bound task")
    parent = None
    for i,row in enumerate(report["history"]):
        step = folder/str(i)
        request = (step/"request.json").read_bytes()
        data = (step/"proposal.json").read_bytes()
        revision = dict(index=i,parent=parent,request=packing.digest(request),proposal=packing.digest(data))
        parent = revision["id"] = packing.digest(encode(revision))
        if any(row[k]!=v for k,v in revision.items()) or json.loads(request)["model_sha256"]!=report["model"]:
            raise ValueError("revision mismatch")
    return evaluate(raw,data,out)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--replay",action="store_true",help="model argument is a run directory")
    p.add_argument("--group",choices=(*GROUPS,"all"),default="feedback")
    p.add_argument("--calls",type=int,default=40)
    p.add_argument("--rounds",type=int,default=3)
    args = p.parse_args()
    if args.replay:
        result = replay(args.model,args.out)
        print(json.dumps(result))
        raise SystemExit(int(result["audit"]!="accepted"))
    raw = packing.read(args.model)
    groups = GROUPS if args.group=="all" else [args.group]
    if args.group=="all":
        args.out.mkdir(parents=True,exist_ok=False)
    for group in groups:
        path = args.out/group if args.group=="all" else args.out
        result = run(raw,path,group,args.calls,args.rounds)
        print(json.dumps(result),flush=True)


if __name__=="__main__":
    main()
