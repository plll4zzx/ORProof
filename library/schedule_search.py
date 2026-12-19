"""Editable sites of the input-order scheduling seed, with host-owned boundaries."""
from copy import deepcopy

from core.math import Diagnostic
from core.program import lower
from core.synthesis.patches import PATCH, Slot, Space
from core.synthesis.queue import FRESH, Queue
from .concretize import inspect_point
from .performance import analysis_model
from .schedule_flow import schedule_flow
from .threshold import UNSAVED, derive, specialize


def schedule_space(task, seed):
    flow = schedule_flow(lower(task.contract.problem, seed), seed=True)
    template = deepcopy(seed)
    code = template["body"]

    def locate(role):
        node = template
        path = flow[role].path.split("/")[1:]
        for key in path[:-1]:
            node = node[int(key)] if isinstance(node, list) else node[key]
        return node, int(path[-1])

    def name(role):
        body, index = locate(role)
        return body[index][1]

    cursor, job, load, machine = map(name, ("cursor", "position", "load", "machine"))
    position, at = locate("position")
    choices, choose = locate("choice")
    parent, before = locate("pack")
    if parent is not code or position is not choices:
        raise Diagnostic("E_SITE", "/body", "top-level scheduling loop", "nested")
    statements = ("let", "state", "if", "while", "update", "call")
    template["procedures"].append(Slot("helpers", "procedures", [], ("n", "p"),
                                       (*statements, "return"), 48))
    # A seed local named "first" must not inherit the preprocessing output permission.
    reads = ("n", "p", cursor)
    if not any(row[0] in ("let", "state", "call") and row[1] == "first"
               for row in (*code[:before], *position[:at])):
        reads += ("first",)
    position[at] = Slot("position", "statements", [position[at]], reads,
                        statements, 24, job, ("Nat", "Int"))
    choices[choose][4] = Slot("preference", "expression", choices[choose][4],
                              ("n", "p", load, cursor, job, machine), (), 1)
    code.insert(before, Slot("preprocess", "statements", [], ("n", "p"), statements, 48))
    space = Space(task, template)
    if space.seed.source != seed:
        raise Diagnostic("E_SITE", "/template", "unchanged seed", "different source")
    return space


def parameter_patch(space, revision, value):
    expected = specialize(revision.program, value)
    guard = schedule_flow(revision.program)["compare"]
    slot, statement = space.edit_body(revision, "preprocess", guard.path)
    new = schedule_flow(expected)["compare"].args[0]
    statement[1][1][1], statement[1][2][1] = (term.args[0].value for term in new.args)
    patch = dict(schema=PATCH, task=space.task.id, base=revision.id,
                 edits=[dict(op="fill", node="preprocess", body=slot)])
    result = space.apply(revision, patch)
    if result.program.id != expected.id:
        raise Diagnostic("E_SUBJECT", guard.path, expected.id, result.program.id)
    return result


def schedule_queue(space, instances, patches, **options):
    def expand(revision, limit, prior):
        saved = UNSAVED
        if prior is not FRESH:
            if type(prior) is not dict:
                raise Diagnostic("E_EVIDENCE", "/expansion", "recorded expansion", "missing")
            if prior.get("status") != "open":
                saved = prior.get("certificate")
        try:
            candidate, cert = derive(revision.program, space.task, saved, limit=limit)
        except Diagnostic as exc:
            if saved is not UNSAVED:
                raise
            return None, dict(status="open", diagnostic=exc.record())
        if candidate is None:
            return None, dict(status="no_sufficient_parameter", certificate=cert)
        child = revision if candidate.id == revision.program.id else parameter_patch(
            space, revision, cert["projection"]["result"]["parameter"])
        if child.program.id != candidate.id:
            raise Diagnostic("E_SUBJECT", "/candidate", candidate.id, child.program.id)
        return child, dict(status="derived", target=child.id, certificate=cert)

    def hint(revision, point):
        try:
            return inspect_point(analysis_model(revision.program, space.task), point)
        except Diagnostic as exc:
            return dict(status="unmatched", scope="abstract", point=point, counterexample=False,
                        diagnostic=exc.record())

    return Queue(space, instances, patches, expand=expand, hint=hint, **options)
