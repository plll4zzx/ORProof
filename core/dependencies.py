"""Separate revision-bound obligations from the hypotheses of local lemmas."""
from core.math import identity


def loop_writes(procedure, header):
    """Overapproximate writes on the true edge up to, but not past, this back edge.

    The lowerer emits structured control flow and assigns a fresh slot to every
    declaration and call result. Search instructions also overwrite implicit fields.
    Follow both successors of an inner loop, choice or conditional, including
    paths that may return early. No source location is used to infer control flow.
    """
    seen, pending, slots = {header}, [procedure.blocks[header].next], set()
    root = procedure.blocks[procedure.entry]
    fields = dict(root.args[0]) if root.op=="frontier" else {}
    if fields:
        slots.add(fields["left"])
    while pending:
        pc = pending.pop()
        if pc < 0 or pc in seen:
            continue
        seen.add(pc)
        block = procedure.blocks[pc]
        if fields and block.op in ("split","visit","exclude","prune","focus"):
            slots.update(slot for key,slot in fields.items() if key!="bounded")
        if block.op == "update":
            slots.update(slot for slot, _, _ in block.args)
        elif block.op == "choose":
            slots.add(block.args[0])
        pending.extend((block.next, block.alternate))
    return sorted(slots)


def program_graph(current):
    program = current.revision.program
    task = current.analysis
    # Keep every immutable input in scope, including the host edit policy. Only
    # the revision varies inside one such scope.
    scope = identity("program-context.v1", [current.task_ref, current.instance.id, task.id,
                                           task.contract.id, task.computation.id, task.trust])
    sites, calls, interfaces = {}, {}, {}
    for p in program.procedures:
        interfaces[p.name] = identity("procedure-interface.v1", [scope, p.key()[:7], p.entry])
        calls[p.name] = sorted({b.args[1] for b in p.blocks if b.op == "call"})
        for pc, b in enumerate(p.blocks):
            key = b.key()
            parts = {"step": key}
            if b.op == "while":
                parts["frame"] = loop_writes(p, pc)
            if b.op == "choose":
                # The ascending stable selector is separate from the guard.
                args = key[1]
                parts = {"step": [key[0], args[:3]+args[4:], *key[2:]],
                         "score": [args[3], "ascending-stable-min.v1"]}
            for facet, value in parts.items():
                name = b.path+"#"+facet
                sites[name] = dict(procedure=p.name, block=pc, path=b.path, facet=facet,
                                   key=identity("program-site.v1", [scope, p.name, pc, name, value]))
                if facet == "frame":
                    sites[name]["writes"] = value

    # Hash each reachable subgraph as a set, not by recursive expansion. A
    # recursive helper and its callers must all lose their old implementation
    # summaries on a body edit, even if the helper's public contract is intact.
    summaries = {}
    for name in calls:
        seen, todo = set(), [name]
        while todo:
            k = todo.pop()
            if k not in seen:
                seen.add(k)
                todo.extend(calls[k])
        deps = [v["key"] for k, v in sorted(sites.items()) if v["procedure"] in seen]
        signature = [[k, interfaces[k], calls[k]] for k in sorted(seen)]
        summaries[name] = dict(calls=calls[name], reaches=sorted(seen),
                               key=identity("procedure-closure.v1", [name, signature, deps]))
    return dict(schema="orproof.program-dependencies.v1", scope=scope, interfaces=interfaces,
                sites=sites, procedures=summaries, program=program.id)


def compare_graphs(before, after):
    def edits(left, right):
        return dict(removed=sorted(left.keys()-right.keys()), added=sorted(right.keys()-left.keys()),
                    changed=sorted(k for k in left.keys() & right.keys() if left[k] != right[k]))
    return {k: edits(before[k], after[k]) for k in ("sites", "interfaces", "procedures")}


def compare_local(before, after):
    """Cold replay must derive the same reuse eligibility, without reading cached proofs."""
    left = {n["site"]:n for n in before["goals"]}
    right = {n["site"]:n for n in after["goals"]}
    changed, reusable, retry = [], [], []
    for k in sorted(left.keys() & right.keys()):
        a, b = left[k], right[k]
        if a["key"] != b["key"]:
            deps = sorted(x for x in a["uses"].keys() | b["uses"].keys()
                          if a["uses"].get(x) != b["uses"].get(x))
            if a["proposition"] != b["proposition"]:
                deps.append("proposition")
            if a.get("strides") != b.get("strides"):
                deps.append("strides")
            if before["scope"] != after["scope"]:
                deps.append("scope")
            changed.append(dict(site=k, old=a["key"], new=b["key"], causes=deps))
        elif a["status"] == b["status"] == "proved":
            reusable.append(k)
        else:
            retry.append(k)
    return dict(changed=changed, reusable=reusable, retry=retry,
                removed=sorted(left.keys()-right.keys()), added=sorted(right.keys()-left.keys()))
