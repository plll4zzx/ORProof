"""Match named control-flow roles without modifying the executable program.

The reductions here preserve values only. Callers must separately check visibility,
effects and absence of cost limits before translating the matched graph.
"""
from collections import defaultdict
from dataclasses import dataclass, replace

from core.math import Diagnostic, SCALARS, Term


def _reads(obj):
    if isinstance(obj, Term):
        if obj.op == "global":
            yield obj.value
        yield from _reads(obj.args)
    elif isinstance(obj, tuple):
        for x in obj:
            yield from _reads(x)


def _total(t):
    # In particular, indexing, division, reductions, allocations and oracles are excluded.
    return (t.kind in SCALARS and t.op in ("literal", "global", "+", "-", "*", "==", "<", "<=")
            and all(_total(a) for a in t.args))


def _inline(call, proc, consumer):
    """Recognize an immediate, single-use scalar definition with no side conditions."""
    target, _, args, recursive = call.args
    if (recursive or proc.requires or proc.decreases is not None or len(proc.blocks) != 1
            or proc.entry != 0 or proc.result not in SCALARS or not all(_total(a) for a in args)
            or consumer.op not in ("let", "state") or consumer.args[2] is not None
            or consumer.args[1].op != "global" or consumer.args[1].value != target):
        return None
    ret = proc.blocks[0]
    if ret.op != "return" or ret.next != -1 or ret.alternate != -1:
        return None
    value, = ret.args
    if not _total(value) or value.kind != proc.result:
        return None
    for post in proc.ensures:
        if (post.op != "==" or post.args[0].op != "global" or post.args[0].value != "result"
                or post.args[1] != value):
            return None
    actual = {name: a for (name, _), a in zip(proc.params, args)}
    if not set(_reads(value)) <= actual.keys():
        return None

    def bind(t):
        if t.op == "global":
            return actual[t.value]
        return replace(t, args=tuple(bind(x) for x in t.args))

    return replace(consumer, args=(consumer.args[0], bind(value), None))


@dataclass(frozen=True)
class Flow:
    blocks: dict
    roles: dict
    reductions: tuple

    def __getitem__(self, role):
        return self.blocks[role]

    def slot(self, role):
        return self[role].args[0]

    def record(self):
        return dict(roles=self.roles.copy(), reductions=list(self.reductions))


@dataclass(frozen=True)
class ValueView:
    procedure: object
    original: tuple
    reductions: tuple

    def record(self):
        return dict(original=list(self.original), reductions=list(self.reductions))


def value_view(main, helpers=()):
    """Preserve the original local symbols, source paths and inverse map for proof origins."""
    procs = {p.name: p for p in helpers}
    blocks = dict(enumerate(main.blocks))
    skipped, reductions = set(), []
    uses, incoming = defaultdict(set), defaultdict(set)
    for pc, b in blocks.items():
        for name in _reads(b.args):
            uses[name].add(pc)
        for edge in (b.next, b.alternate):
            incoming[edge].add(pc)
    for pc, b in list(blocks.items()):
        if b.next not in blocks or b.alternate != -1:
            continue
        if (b.op == "let" and not uses[b.args[0]] and b.args[2] is None and _total(b.args[1])):
            skipped.add(pc)
            reductions.append(dict(rule="unused_scalar", block=pc, path=b.path))
        if (b.op == "call" and b.args[1] in procs and uses[b.args[0]] == {b.next}
                and b.next != main.entry and incoming[b.next] == {pc}):
            consumer = _inline(b, procs[b.args[1]], blocks[b.next])
            if consumer is not None:
                skipped.add(pc)
                blocks[b.next] = consumer
                reductions.append(dict(rule="inline_scalar", block=pc, path=b.path,
                                       procedure=b.args[1], consumer=b.next))

    original = tuple(pc for pc in blocks if pc not in skipped)
    targets = {pc: i for i, pc in enumerate(original)}
    targets[-1] = -1

    def follow(pc):
        chain = set()
        while pc in skipped and pc not in targets:
            if pc in chain:
                raise Diagnostic("E_ENCODING", blocks[pc].path, "linear scalar definition", pc)
            chain.add(pc)
            pc = blocks[pc].next
        if pc not in targets:
            raise Diagnostic("E_ENCODING", "/flow", "valid edge", pc)
        for prior in chain:
            targets[prior] = targets[pc]
        return targets[pc]

    entry = follow(main.entry)
    kept = tuple(replace(blocks[i], next=follow(blocks[i].next), alternate=follow(blocks[i].alternate))
                 for i in original)
    if not skipped <= targets.keys():
        raise Diagnostic("E_ENCODING", "/flow", "accounted scalar definitions", sorted(skipped))
    removed = {blocks[i].args[0] for i in skipped}
    layout = tuple(d for d in main.layout if d[0] not in removed)
    return ValueView(replace(main, blocks=kept, entry=entry, layout=layout), original, tuple(reductions))


def match(view, pattern, start):
    """Check a bijection between reachable blocks and named roles, including both edges."""
    blocks = view.procedure.blocks
    roles, seen = {}, set()
    pending = [(start, view.procedure.entry)]
    while pending:
        role, pc = pending.pop()
        if role is None:
            if pc != -1:
                raise Diagnostic("E_ENCODING", "/flow", "no successor", pc)
            continue
        if role in roles:
            if roles[role] != pc:
                raise Diagnostic("E_ENCODING", "/flow/"+role, roles[role], pc)
            continue
        if not 0 <= pc < len(blocks) or pc in seen:
            raise Diagnostic("E_ENCODING", "/flow/"+role, "distinct reachable block", pc)
        b = blocks[pc]
        op, yes, *other = pattern[role]
        if b.op != op:
            raise Diagnostic("E_ENCODING", b.path, dict(role=role, op=op), b.op)
        roles[role] = pc
        seen.add(pc)
        pending.extend(((other[0] if other else None, b.alternate), (yes, b.next)))
    if len(blocks) != len(seen) or set(roles) != set(pattern):
        raise Diagnostic("E_ENCODING", "/flow", "complete role and edge coverage", sorted(seen))
    return Flow({k: blocks[pc] for k, pc in roles.items()},
                {k: view.original[pc] for k, pc in roles.items()}, view.reductions)
