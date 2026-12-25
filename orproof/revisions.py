"""One process, one linear revision history, one sealed seed per proof domain."""
from contextvars import ContextVar
from copy import copy
from dataclasses import dataclass
from os import getpid
from pathlib import Path

from core.math import identity
from formal import kernel


_current = ContextVar("orproof_revision",default=None)


@dataclass
class Seed:
    selection: tuple
    binding: str
    session: object
    artifact: bytes


class History:
    """Only a completed step can lend modules to its immediate successor."""
    def __init__(self):
        self.pid = getpid()
        self.previous = None
        self.seeds = {}
        self.closed = False
        self.running = False

    def __enter__(self):
        return self

    def __exit__(self,*args):
        self.closed = True
        self.seeds.clear()

    def study(self,*args,**kwargs):
        from .driver import study
        if self.closed or self.running or self.pid!=getpid() or _current.get() is not None:
            raise ValueError("expected an active local revision history")
        self.running = True
        token = _current.set(self)
        self.pending = {}
        self.scope = None
        try:
            report = study(*args,**kwargs)
            # Keep only independent seeds whose root was checked against the
            # cold proof, even when the latter still has open obligations.
            keep = not report.get("issue") or report["issue"].get("classification") in (
                "proof_open","counterexample")
            self.previous = report.get("revision") if keep else None
            self.seeds = dict(self.pending) if self.previous else {}
            return report
        except BaseException:
            self.seeds.clear()
            self.previous = None
            raise
        finally:
            self.pending.clear()
            self.running = False
            _current.reset(token)


def bind(report,unit):
    history = _current.get()
    if history is None:
        return
    if report.get("parent")!=history.previous or not history.previous:
        history.seeds.clear()
    imports = {name:[edge["file"] for edge in m["imports"]]
               for name,m in unit.get("modules",{}).items()}
    history.scope = identity("revision.scope.v1",[
        report["inventory"],report["action"],report.get("task"),unit["model"],imports,
        report.get("shared_policy"),report["depth"]])


def previous(domain):
    history = _current.get()
    return history.seeds.get(domain) if history else None


def binding(domain,version,key,declared,dependencies):
    history = _current.get()
    if history is None:
        return None
    if history.scope is None or history.pid!=getpid():
        raise ValueError("unbound proof session")
    return identity("revision.seed.v1",[history.scope,domain,version,sorted(kernel.APPROVED_AXIOMS),
                                         key,declared,dependencies])


def capture(session,key,selection,scope):
    if scope is None:
        return None
    # Snapshot only the successful seed audit. Session.audit replaces the
    # cache when checking the root, including when that check fails.
    artifact = session.work/("Part"+key+".olean")
    if artifact.is_symlink() or not artifact.is_file():
        raise ValueError("missing shared module")
    return Seed(tuple(selection),scope,copy(session),artifact.read_bytes())


def restore(seed,directory,key):
    # No paths from the previous receipt or from a former temp directory.
    # Session.audit must recheck the artifact seal before any Lean import.
    session = copy(seed.session)
    session.work = directory
    with (directory/("Part"+key+".olean")).open("xb") as target:
        target.write(seed.artifact)
    return session


def commit(domain,seed):
    if seed is not None:
        _current.get().pending[domain] = seed


def series(raw,source,out,depth=None,*,entry,revisions,shared_policy,previous=None,receipt=None,**options):
    """Rebuild each chain from source. Runtime observations are separate from receipts."""
    from core.math import load
    from .driver import check, compare_receipt, control_result, save, study
    check(shared_policy in ("compare","isolate"),"use isolate or compare for a revision series")
    out.mkdir(parents=True)
    controls,totals,records = {},{},{}
    modes = ("cold","isolate","session") if shared_policy=="compare" else ("session",)
    for mode in modes:
        parent = previous
        rows = records[mode] = []
        costs = []
        with History() as history:
            run = history.study if mode=="session" else study
            for i,path in enumerate([entry,*revisions]):
                relative = Path(mode)/str(i)
                folder = out/relative
                text = path.read_bytes().decode("utf8") if i else source
                report = run(raw,text,folder,depth,previous=parent,entry=path,
                             shared_policy="cold" if mode=="cold" else "isolate",**options)
                cost = load(folder/"cost.json")
                feedback = load(folder/"feedback.json")
                attempts = cost["modules"]["attempts"]
                common = control_result(folder,report,cost)
                verdict = identity("revision.control.v1",common)
                check(controls.setdefault(i,verdict)==verdict,"revision inputs or results disagree")
                if receipt:
                    compare_receipt(receipt/relative,folder,report)
                    check(load(receipt/relative/"feedback.json")==feedback,"feedback mismatch")
                retained = {domain:w["hits"] for domain,w in
                            (("math",feedback["math_work"]),("composition",feedback["work"]))
                            if any(a["stage"]=="retained" for a in w.get("attempts",[]))}
                rows.append(dict(revision=report["revision"],parent=report.get("parent"),
                                 status=report["status"],control=verdict,retained=retained))
                costs.append(dict(elapsed_ns=cost["elapsed_ns"],count=len(attempts),
                                  submitted_bytes=cost["modules"]["submitted_bytes"]))
                parent = folder
        totals[mode] = dict(steps=costs,**{k:sum(row[k] for row in costs) for k in costs[0]})
    result = dict(schema="orproof.series.v1",policies=records,status=report["status"],
                  revision=report["revision"],inventory=report["inventory"])
    if receipt:
        check(load(receipt/"series.json")==result,"series mismatch")
    save(out/"series.json",result)
    save(out/"cost.json",dict(schema="orproof.series-cost.v1",policies=totals))
    return result
