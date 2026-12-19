"""Named control and data roles for input-order and two-stage list scheduling."""
from core.analysis.flow import match, value_view
from core.math import Diagnostic

COMMON = {
    "plan": ("state", "empty"),
    "empty": ("if", "early", "load"),
    "early": ("return", None),
    "load": ("state", "cursor"),
    "cursor": ("state", "machine"),
    "pack": ("while", "position", "answer"),
    "least": ("call", "choice"),
    "choice": ("choose", "place"),
    "place": ("update", "pack"),
    "answer": ("return", None),
}
INPUT_ORDER = dict(COMMON, machine=("state", "pack"), position=("let", "least"))
SCAN = dict(COMMON, machine=("state", "bound"), bound=("let", "first"),
            first=("state", "index"), index=("state", "scan"),
            scan=("while", "compare", "pack"), compare=("if", "hit", "skip"),
            hit=("update", "scan"), skip=("update", "scan"),
            position=("state", "front"), front=("if", "promote", "shift"),
            promote=("update", "least"), shift=("if", "move", "least"),
            move=("update", "least"))


def schedule_flow(program, *, seed=False):
    main, *helpers = program.procedures
    flow = match(value_view(main, helpers), INPUT_ORDER if seed else SCAN, "plan")
    if seed:
        term = flow["position"].args[1]
        if term.op != "global" or term.value != flow.slot("cursor"):
            raise Diagnostic("E_SITE", term.path, "input-order position", term.key())
    return flow
