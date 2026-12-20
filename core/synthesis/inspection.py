"""Source locations, lexical context and conservative declaration dependencies."""
from copy import deepcopy

from core.math import Diagnostic, Vector, identity
from core.program import lower
from .patches import Slot, Space, _at, _inside


def _kind(value):
    return ["Vec", value.size, value.element] if isinstance(value, Vector) else value


def _environment(task, source, main, path):
    """Bindings declared by earlier statements in this list or an enclosing list."""
    env = {v.name: _kind(v.kind) for v in task.contract.problem.params}
    layout = {slot: _kind(kind) for slot, kind, _ in main.layout}
    for block in main.blocks:
        if block.op not in ("let", "state", "call"):
            continue
        parent, index = block.path.rsplit("/", 1)
        if path.startswith(parent + "/") and int(index) < int(path[len(parent)+1:].split("/")[0]):
            name = _at(source, block.path)[1]
            env[name] = layout[block.args[0]]
    return env


def score_space(task, source, *, guards=False):
    """Open preferences by default. Only the host can enable admissibility edits."""
    main = lower(task.contract.problem, source).procedures[0]
    template = deepcopy(source)
    for pc, block in enumerate(main.blocks):
        if block.op == "choose":
            node = _at(template, block.path)
            names = _environment(task, source, main, block.path)
            if guards:
                node[3] = Slot(f"guard.{pc}", "guard", node[3], tuple(names), (), 1)
            node[4] = Slot(f"score.{pc}", "expression", node[4], tuple(names), (), 1)
    return Space(task, template)


def inspect_sites(space, revision, writable, node=None):
    if node is not None and (type(node) is not str or node not in space.slots):
        raise Diagnostic("E_SITE", "/node", list(space.slots), node)
    main = revision.program.procedures[0]
    locations = space.locations(revision)
    result = {}
    for key, site in space.slots.items():
        if node is not None and key != node:
            continue
        location = locations[key]
        env = _environment(space.task, revision.source, main, location["anchor"])
        context = {name: env[name] for name in site.reads if name in env}
        expected = {"expression": "Rat", "guard": "Bool"}.get(site.kind, dict(output=site.output, types=site.types))
        result[key] = dict(site.record(), **location, writable=key in writable, expected=expected,
                           context=context, value=revision.parts[key])
        if site.kind == "guard":
            choice = _at(revision.source, location["anchor"].rsplit("/", 1)[0])
            result[key].update(action=choice[1], extent=choice[2])
    return result


def signatures(space, revision):
    helpers = {root for key, row in space.locations(revision).items()
               if space.slots[key].kind == "procedures" for root in row["roots"]}
    return [dict({k: v for k, v in proc.items() if k != "body"},
                 callable_from_edits=f"/procedures/{i}" in helpers, status="declared")
            for i, proc in enumerate(revision.source["procedures"])]


def goals(space, revision):
    """A structural link to a score is not a dependency of the admissibility guard."""
    locations = space.locations(revision)
    result = revision.program.obligations(space.task)
    for goal in result:
        if "path" not in goal:
            continue
        source = goal["path"]
        if goal["kind"] in ("score_domain", "selector_membership", "selected_successor"):
            source += "/4"
        elif goal["kind"] in ("guard_domain", "progress_or_fallback", "allowed_successors"):
            source += "/3"
        goal["source"] = source
        goal["sites"] = [k for k, site in locations.items() if _inside(source, site["roots"])]
    return result


def compare(space, left, right):
    old, new = (r.program.procedures for r in (left, right))
    before, after = ({p.name: identity("procedure", p.key()) for p in procs} for procs in (old, new))
    direct = {k for k in before.keys() | after.keys() if before.get(k) != after.get(k)}
    affected = direct.copy()
    while True:
        callers = {p.name for p in (*old, *new) for b in p.blocks
                   if b.op == "call" and b.args[1] in affected}
        if callers <= affected:
            break
        affected.update(callers)
    changed = [k for k in space.slots if identity("part", left.parts[k]) != identity("part", right.parts[k])]
    return dict(base=left.id, revision=right.id, sites=changed, declarations=sorted(direct),
                affected=sorted(affected), contract=space.task.contract.id,
                program_changed=left.program.id != right.program.id)
