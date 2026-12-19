"""Bound the dense intermediate allocation before deriving sparse solver rows."""
from core.math import Diagnostic, Vector
from core.search.boxes import MAX_WORK
from core.search.relaxation import derive


def estimate(instance):
    params = dict(instance.parameters)
    n = 0
    for d in instance.problem.decisions:
        width = d.kind.size if isinstance(d.kind, Vector) else 1
        n += params[width] if isinstance(width, str) else width

    def rows(term):
        if term.op == "and":
            return sum(rows(t) for t in term.args)
        return 2 if term.op == "==" else 1

    m = n+sum(rows(term) for term in instance.problem.constraints)
    # Coordinate basis, rows, RHS, objective and offset. Excludes solver internals.
    cells = n*n + m*n + m + n + 1
    return dict(columns=n, rows=m, cells=cells, estimated_bytes=64*cells)


def prepare(instance):
    size = estimate(instance)
    if size["cells"] > MAX_WORK:
        raise Diagnostic("E_BUDGET", "/backend/matrix", dict(max_cells=MAX_WORK), size)
    model = derive(instance)
    if len(model.lp.costs) != size["columns"] or len(model.lp.matrix) != size["rows"]:
        raise Diagnostic("E_DIMENSION", "/backend/matrix", size, "row or column count changed")
    return model
