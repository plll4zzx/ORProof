"""Editable sites of the input-order scheduling seed, with host-owned boundaries."""
from copy import deepcopy

from core.math import Diagnostic
from core.program import lower
from core.synthesis.patches import PATCH, Slot, Space
from core.synthesis.queue import FRESH, Queue
from .concretize import inspect_point
from .performance import analysis_model
from .threshold import UNSAVED, derive, specialize


def schedule_space(task, seed):
    lower(task.contract.problem, seed)
    body = seed["body"]
    if (len(body) != 7 or body[5][0] != "while" or len(body[5][4]) != 4
            or body[5][4][0] != ["let", "j", "i"] or body[5][4][2][0] != "choose"):
        raise Diagnostic("E_SITE", "/body", "input-order assignment loop", "different skeleton")
    template = deepcopy(seed)
    code = template["body"]
    loop = code[5][4]
    statements = ("let", "state", "if", "while", "update", "call")
    template["procedures"].append(Slot("helpers", "procedures", [], ("n", "p"),
                                       (*statements, "return"), 48))
    loop[0] = Slot("position", "statements", [loop[0]], ("n", "p", "i", "first"),
                   statements, 24, "j", ("Nat", "Int"))
    loop[2][4] = Slot("preference", "expression", loop[2][4], ("n", "p", "load", "i", "j", "machine"),
                      (), 1)
    code.insert(5, Slot("preprocess", "statements", [], ("n", "p"), statements, 48))
    space = Space(task, template)
    if space.seed.source != seed:
        raise Diagnostic("E_SITE", "/template", "unchanged seed", "different source")
    return space


def parameter_patch(space, revision, value):
    expected = specialize(revision.program, value)
    slot = deepcopy(revision.parts["preprocess"])
    guard = revision.program.procedures[0].blocks[10]
    path = guard.path.split("/")
    index = int(path[2])-5
    if not 0 <= index < len(slot):
        raise Diagnostic("E_SITE", guard.path, "editable preprocessing guard", index)
    statement = slot[index]
    for key in path[3:]:
        statement = statement[int(key)]
    new = expected.procedures[0].blocks[10].args[0]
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
