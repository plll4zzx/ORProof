"""Exclusive monotonic observations. Never mixed into deterministic proof receipts."""
from contextvars import ContextVar
from functools import wraps
from inspect import signature
import json
from time import perf_counter_ns

_active = ContextVar("orproof_cost",default=None)


class Ledger:
    def __init__(self,budgets):
        self.start = self.last = perf_counter_ns()
        self.current = "overhead"
        self.budgets = budgets
        self.elapsed = {}
        self.calls = {}
        self.compilations = []

    def switch(self,name):
        now = perf_counter_ns()
        prior = self.current
        self.elapsed[prior] = self.elapsed.get(prior,0)+now-self.last
        self.last,self.current = now,name
        return prior

    def finish(self,status,**metadata):
        self.switch("end")
        modules = dict(attempts=self.compilations,count=len(self.compilations),
                       submitted_bytes=sum(r["submitted_bytes"] for r in self.compilations))
        return dict(modules=modules,schema="orproof.cost.observed.v1",status=status,budgets=self.budgets,
                    elapsed_ns=self.last-self.start,exclusive_ns=self.elapsed,
                    calls=self.calls,**metadata)


def measured(name,fn,*args,**kwargs):
    ledger = _active.get()
    if ledger is None:
        return fn(*args,**kwargs)
    ledger.calls[name] = ledger.calls.get(name,0)+1
    previous = ledger.switch(name)
    try:
        return fn(*args,**kwargs)
    finally:
        ledger.switch(previous)


def observe(fn):
    params = signature(fn)
    @wraps(fn)
    def session(*args,**kwargs):
        bound = params.bind(*args,**kwargs)
        bound.apply_defaults()
        a = bound.arguments
        out = a["out"]
        out.mkdir(parents=True)
        ledger = Ledger({k:a[k] for k in ("fuel","limit","timeout_ms","depth","request_limit")})
        token = _active.set(ledger)
        result = {}
        try:
            result = fn(*args,**kwargs)
            return result
        finally:
            _active.reset(token)
            row = ledger.finish(result.get("status","interrupted"),action=a["action"],
                shared_policy=a["shared_policy"],
                revision=result.get("revision"),inventory=result.get("inventory"),
                issue=result.get("issue"),agent=result.get("agent","not_run"),
                parent=result.get("parent"),research_ns=None,
                steps={k:v["steps"] for k,v in result.get("versions",{}).items()},
                prefix_steps=[v["prefix_steps"] for v in result.get("children",[])])
            with (out/"cost.json").open("x",encoding="utf8") as f:
                json.dump(row,f,sort_keys=True)
    return session


def compilation(domain,stage,source,fn,*args):
    """Count submitted Lean modules, including rejected attempts and the cold run."""
    ledger = _active.get()
    if ledger is None:
        return fn(*args)
    row = dict(domain=domain,stage=stage,submitted_bytes=len(source.encode()),status="interrupted")
    ledger.compilations.append(row)
    start = perf_counter_ns()
    try:
        result = fn(*args)
        row["status"] = result[0]
        return result
    finally:
        row["elapsed_ns"] = perf_counter_ns()-start
