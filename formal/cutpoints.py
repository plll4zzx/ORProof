"""Atomic verification of optional, catalogued loop invariants.

A catalog binding proposes a rule. Only the same Lean module proving the
program binding, reachable-state projection and strengthened implications
can discharge the proposal. Never retry those declarations independently.
"""
from copy import deepcopy
from subprocess import TimeoutExpired

from core.math import Diagnostic, identity
from formal import kernel


def adapters(catalog):
    # No task names, dynamic imports from input, or user-provided Lean text.
    if "recover_head@1" in catalog.entries:
        from library import table_cuts
        yield table_cuts


def bind(adapter, catalog, subject):
    ref = adapter.REF
    predicates = (*adapter.PREMISES, adapter.CONCLUSION)
    match = catalog.bind_lemma(ref, "loop_invariant", adapter.THEOREM,
                               [[p, subject] for p in adapter.PREMISES],
                               [adapter.CONCLUSION, subject], {"$p":subject})
    if (match["status"] != "requires_replay" or match["blockers"]
            or match["source"] != "formal/"+adapter.MODULE.replace(".", "/")+".lean"
            or any(catalog.signatures[p] != ("Program",) for p in predicates)):
        raise Diagnostic("E_BINDING", "/entry", "active program invariant", ref)
    return match["revision"]


def verify(adapter, current, generator, report, attempts, cache):
    subject = report["subject"]
    record = dict(entry=adapter.REF, subject=subject, status="open")
    try:
        revision = bind(adapter, current.catalog, subject)
        header = adapter.header(generator.program)
        goals = []
        for node in generator.nodes:
            if node["status"] == "open":
                heads, prefix, conclusion = generator.contexts[node["site"]]
                proposal = adapter.propose(node["kind"], heads)
                if proposal:
                    premise, proof = proposal
                    # Only the extra premise is supplied by the adapter.
                    prop = f"{prefix} (head : {premise}) : {conclusion}"
                    if len(prop) > 32000:
                        return dict(record, reason="E_BUDGET")
                    goals.append((node, prop, proof))
    except Diagnostic as exc:
        return dict(record, reason=exc.code)
    if not goals:
        return dict(record, reason="no_match")
    files = ("cutpoints.py", "../core/knowledge.py", *adapter.SOURCES)
    sources = {f:kernel.digest((kernel.ROOT/f).read_text(encoding="utf8")) for f in files}
    graph = generator.graph
    uses = {k:v["key"] for k,v in graph["sites"].items()}
    uses.update({":"+k:v for k,v in graph["interfaces"].items()})
    binding = identity("loop-binding.v1", [subject, report["scope"], revision, sources,
                                         uses, header, adapter.NAMES])
    uses["cut:"+adapter.REF] = binding
    changes, declarations = [], {}
    for node, prop, proof in goals:
        key = identity("loop-cut.v1", [binding, node["key"], prop, proof])
        name = "cutGoal"+key
        declarations[name] = f"theorem {name} {prop} := {proof}\n"
        changes.append((node, dict(key=key, theorem=name, uses=uses.copy(), proposition=prop,
                                   cut=binding, without_cut=node.copy())))
    names = [*adapter.NAMES, *declarations]
    source = header + "".join(declarations.values()) + "".join(
        f"run_cmd ORProof.audit `{name}\n" for name in names if name not in adapter.AUDITED)
    module = kernel.digest(source)
    record.update(binding=binding, revision=revision, sources=sources, module=module,
                  sites=[n["site"] for n, _ in changes], declarations=names)
    token = (binding, module)
    reused = cache is not None and token in cache
    if reused:
        axioms = deepcopy(cache[token])
        status = "accepted"
    else:
        built = kernel.lake(kernel.ROOT, "build", adapter.MODULE)
        if built.returncode:
            return dict(record, reason="build_failed")
        status, axioms, _ = kernel.audited_module(kernel.ROOT, source, names)
    if status == "unknown" or (status == "accepted" and not kernel.valid_audit(names, axioms)):
        status = "incomplete_audit"
    attempts.append(dict(module=module, declarations=names, status="reused" if reused else status))
    if status != "accepted":
        return dict(record, reason=status)
    if not reused and cache is not None:
        cache[token] = deepcopy(axioms)
    for node, change in changes:
        node.pop("reason")
        node.update(change, status="proved", axioms=axioms[change["theorem"]])
    return dict(record, status="proved", axioms=axioms, target_source=source)


def strengthen(current, generator, report, attempts, cache):
    if not report["pending"] or kernel.transport.get() is not None:
        return
    for adapter in adapters(current.catalog):
        try:
            record = verify(adapter, current, generator, report, attempts, cache)
        except (OSError, RuntimeError, TimeoutExpired):
            record = dict(entry=adapter.REF, subject=report["subject"], status="open",
                          reason="backend_unavailable")
        report.setdefault("cutpoints", []).append(record)
    if "cutpoints" in report:
        report["without_cuts"] = {k:report[k] for k in ("proved", "pending", "status")}
        pending = sum(node["status"] == "open" for node in generator.nodes)
        report.update(proved=len(generator.nodes)-pending, pending=pending,
                      status="open" if pending else "local_only")
