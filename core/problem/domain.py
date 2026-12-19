"""Finite Cartesian decision domains, independent of the objective and search order."""
from core.math import Diagnostic, Vector


def decision_domain(instance, limit):
    """Return (cardinality, lazy points) or None before expanding an oversized box."""
    if type(limit) is not int or limit < 1:
        raise Diagnostic("E_BUDGET", "/limit", "positive integer", limit)
    sizes = dict(instance.parameters)
    layout = []
    count = 1
    for d in instance.problem.decisions:
        vector = isinstance(d.kind, Vector)
        n = d.kind.size if vector else 1
        if isinstance(n, str):
            n = sizes[n]
        low, high = d.domain
        width = high - low + 1
        if n > max(100000, limit):
            return None
        if width > 1:
            if n >= limit.bit_length() or width ** n > limit // count:
                return None
            count *= width ** n
        layout.append((d.name, vector, n, low, width))

    def points():
        for index in range(count):
            point = {}
            for name, vector, n, low, width in layout:
                values = []
                for _ in range(n):
                    index, offset = divmod(index, width)
                    values.append(low + offset)
                point[name] = tuple(values) if vector else values[0]
            yield point

    return count, points()
