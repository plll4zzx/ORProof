"""Host-owned syntax slots and immutable, recompiled program revisions."""
from copy import deepcopy
from dataclasses import asdict, dataclass

from core.math import Diagnostic, Term, fields, identity
from core.program import lower

PATCH = "orproof.patch.v1"
SPACE = "orproof.patch-space.v1"
EXPRESSIONS = ("expression", "guard")


@dataclass(frozen=True)
class Slot:
    name: str
    kind: str
    initial: object
    reads: tuple
    operations: tuple
    limit: int
    output: str = ""
    types: tuple = ()

    def record(self):
        return dict(asdict(self), writes="new_locals_only")


@dataclass(frozen=True)
class Revision:
    id: str
    space: str
    parent: object
    patch: object
    source: dict
    program: object
    parts: dict

    def record(self):
        return dict(id=self.id, space=self.space, parent=self.parent, patch=deepcopy(self.patch),
                    program=self.program.id, source=identity("source", self.source),
                    changed=[] if self.patch is None else [e["node"] for e in self.patch["edits"]])


def _reads(obj):
    if isinstance(obj, Term):
        if obj.op == "global":
            yield obj
        yield from _reads(obj.args)
    elif isinstance(obj, tuple):
        for x in obj:
            yield from _reads(x)


def _at(raw, path):
    for key in path.split("/")[1:]:
        raw = raw[int(key)] if isinstance(raw, list) else raw[key]
    return raw


def _render(template, parts, anchors=None):
    """Only the host template contains Slot objects. Agent data is copied literally."""
    locations = {k: [] for k in parts}

    def build(node, path):
        if isinstance(node, Slot):
            if anchors is not None:
                anchors[node.name] = path
            locations[node.name].append(path)
            return deepcopy(parts[node.name])
        if type(node) is list:
            result = []
            for entry in node:
                if isinstance(entry, Slot) and entry.kind not in EXPRESSIONS:
                    if anchors is not None:
                        anchors[entry.name] = f"{path}/{len(result)}"
                    for item in parts[entry.name]:
                        locations[entry.name].append(f"{path}/{len(result)}")
                        result.append(deepcopy(item))
                else:
                    result.append(build(entry, f"{path}/{len(result)}"))
            return result
        if type(node) is dict:
            return {k: build(v, path+"/"+k) for k, v in node.items()}
        return node

    return build(template, ""), locations


def _inside(path, roots):
    return any(path == key or path.startswith(key+"/") for key in roots)


def _check_slot(task, source, program, site, roots, helpers):
    main = program.procedures[0]
    reads = None
    if site.kind in EXPRESSIONS:
        index = 3 if site.kind == "guard" else 4
        choices = [b for b in main.blocks if b.op == "choose" and f"{b.path}/{index}" in roots]
        if len(choices) != 1:
            raise Diagnostic("E_SITE", site.name, "one choice expression", roots)
        checks = [(main, [], choices[0].args[index-1])]
    elif site.kind == "procedures":
        checks = [(proc, proc.blocks, (proc.requires, proc.ensures, proc.decreases))
                  for i, proc in enumerate(program.procedures[1:]) if f"/procedures/{i}" in roots]
    else:
        checks = [(main, [b for b in main.blocks if _inside(b.path, roots)], ())]
    count = sum(len(bs) for _, bs, _ in checks)
    if count > site.limit:
        raise Diagnostic("E_BUDGET", site.name, site.limit, count)
    inputs = {v.name for v in task.contract.problem.params}
    produced = not site.output
    for proc, blocks, extra in checks:
        local = {b.args[0] for b in blocks if b.op in ("let", "state", "call")}
        visible = set(site.reads) | local | {k for k, _ in proc.params}
        if proc is not main:
            visible.add("result")
        layout = {name: kind for name, kind, _ in proc.layout}
        for b in proc.blocks:
            if b.op in ("let", "state", "call"):
                name = _at(source, b.path)[1]
                if name in site.reads:
                    visible.add(b.args[0])
                if (site.output and b.path in roots and name == site.output
                        and layout[b.args[0]] in site.types):
                    produced = True
        for b in blocks:
            if b.op not in site.operations or (b.op == "call" and b.args[1] not in helpers):
                raise Diagnostic("E_PERMISSION", b.path, list(site.operations), b.op)
            if b.op == "call":
                # A helper's own input permissions must not widen its caller's.
                if reads is None:
                    reads = program.read_sets()
                for field in reads[b.args[1]]["transitive"]:
                    if field not in site.reads:
                        raise Diagnostic("E_PERMISSION", b.path, list(site.reads), field)
                    task.computation.require_read(field, b.path)
            if b.op == "update":
                for target, _, _ in b.args:
                    if target not in local:
                        raise Diagnostic("E_WRITE", b.path, "state declared within this slot", target)
        for term in _reads((extra, *(b.args for b in blocks))):
            if term.value not in visible:
                raise Diagnostic("E_PERMISSION", term.path, list(site.reads), term.value)
            if term.value in inputs:
                task.computation.require_read(term.value, term.path)
    if not produced:
        raise Diagnostic("E_OUTPUT", site.name, [site.output, *site.types], "missing or wrong type")


class Space:
    def __init__(self, task, template):
        self.task = task
        self._template = deepcopy(template)
        self.slots = {}

        def describe(x):
            if isinstance(x, Slot):
                if x.name in self.slots:
                    raise Diagnostic("E_DUPLICATE", "/space", "unique slot", x.name)
                self.slots[x.name] = x
                return dict(slot=x.record())
            if type(x) is list:
                return [describe(v) for v in x]
            if type(x) is dict:
                return {k: describe(v) for k, v in x.items()}
            return x

        self.id = identity(SPACE, [task.id, describe(self._template)])
        self.seed = self._compile({k: s.initial for k, s in self.slots.items()}, None, None)

    def inspect(self):
        return dict(schema=SPACE, id=self.id, task=self.task.id, base=self.seed.id,
                    program=self.seed.program.id, slots=[s.record() for s in self.slots.values()])

    def locations(self, revision):
        """An empty statement slot has an insertion point but owns no source nodes."""
        anchors = {}
        _, roots = _render(self._template, revision.parts, anchors)
        return {name: dict(anchor=anchors[name], roots=paths) for name, paths in roots.items()}

    def edit_body(self, base, site, path):
        """Return a copy of a statement slot and the node at an original source path."""
        _, roots = _render(self._template, base.parts)
        for index, root in enumerate(roots.get(site, ())):
            if _inside(path, (root,)):
                body = deepcopy(base.parts[site])
                return body, _at(body[index], path[len(root):])
        raise Diagnostic("E_SITE", path, site, "outside slot")

    def _compile(self, parts, parent, patch):
        raw, locations = _render(self._template, parts)
        program = lower(self.task.contract.problem, raw)
        program.bind(self.task)
        helpers = {p.name for i, p in enumerate(program.procedures[1:])
                   if any(f"/procedures/{i}" in locations[k]
                          for k, slot in self.slots.items() if slot.kind == "procedures")}
        for key, site in self.slots.items():
            _check_slot(self.task, raw, program, site, locations[key], helpers)
        rid = identity("revision.v1", [self.id, parent, program.id, raw, patch])
        return Revision(rid, self.id, parent, deepcopy(patch), raw, program, deepcopy(parts))

    def apply(self, base, patch, *, writable=None):
        fields(patch, "/patch", ("schema", "task", "base", "edits"))
        if patch["schema"] != PATCH:
            raise Diagnostic("E_SCHEMA", "/patch/schema", PATCH, patch["schema"])
        if patch["task"] != self.task.id or base.space != self.id:
            raise Diagnostic("E_SCOPE", "/patch/task", self.task.id, patch["task"])
        if patch["base"] != base.id:
            raise Diagnostic("E_STALE", "/patch/base", base.id, patch["base"])
        allowed = set(self.slots) if writable is None else set(self.slots).intersection(writable)
        edits = patch["edits"]
        if type(edits) is not list or not edits:
            raise Diagnostic("E_PATCH", "/patch/edits", "nonempty edit list", edits)
        parts, changed = deepcopy(base.parts), set()
        for i, edit in enumerate(edits):
            loc = f"/patch/edits/{i}"
            name = edit.get("node") if type(edit) is dict else None
            if type(name) is not str or name not in allowed:
                raise Diagnostic("E_PERMISSION", loc+"/node", sorted(allowed), name)
            if name in changed:
                raise Diagnostic("E_DUPLICATE", loc, "single edit per slot", name)
            changed.add(name)
            site = self.slots[name]
            key = "expression" if site.kind in EXPRESSIONS else "body"
            fields(edit, loc, ("op", "node", key))
            if edit["op"] != "fill" or (key == "body" and type(edit[key]) is not list):
                raise Diagnostic("E_PATCH", loc, "fill "+key, edit)
            parts[name] = deepcopy(edit[key])
        original = self._compile(base.parts, base.parent, base.patch)
        if original.id != base.id or original.record() != base.record():
            raise Diagnostic("E_STALE", "/patch/base", "unchanged revision", base.id)
        try:
            return self._compile(parts, base.id, patch)
        except Diagnostic as exc:
            # Mapping against the parent would be wrong after insertions or deletions.
            _, roots = _render(self._template, parts)
            for i, edit in enumerate(edits):
                name = edit["node"]
                pointer = f"/patch/edits/{i}"
                if exc.path == name:
                    exc.patch_path = pointer
                for j, root in enumerate(roots[name]):
                    if _inside(exc.path, (root,)):
                        field = "/expression" if "expression" in edit else f"/body/{j}"
                        exc.patch_path = pointer + field + exc.path[len(root):]
            raise
