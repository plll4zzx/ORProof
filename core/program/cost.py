"""Deterministic interpreter charges. Machine timings live outside replay evidence."""
from collections import Counter

from core.analysis.spec import PHASES
from core.math import Vector

UNITS = ("steps", "reads", "writes", "comparisons", "vector_updates", "solver_calls", "region_work")


def input_size(instance, encoding):
    """Prefix-free natural codes, explicit sign for Int, declared order and shapes."""
    def natural(n):
        return n + 1 if encoding == "unary" else 2 * (n + 1).bit_length() - 1

    def bits(kind, x):
        if kind == "Bool":
            return 1
        if kind == "Rat":
            return 1 + natural(abs(x.numerator)) + natural(x.denominator)
        return int(kind == "Int") + natural(abs(x))

    lengths = {}
    values = dict(instance.parameters)
    for decl in instance.problem.params:
        kind, value = decl.kind, values[decl.name]
        if isinstance(kind, Vector):
            lengths[decl.name] = sum(bits(kind.element, x) for x in value)
        else:
            lengths[decl.name] = bits(kind, value)
    return dict(encoding=encoding, code="unary" if encoding == "unary" else "gamma_plus_one",
                bits=sum(lengths.values()), by_parameter=lengths)


class Meter:
    def __init__(self):
        self.totals = dict.fromkeys(UNITS, 0)
        self.phases = {name: dict.fromkeys(UNITS, 0) for name in PHASES}
        self.phase = "compute"
        self.at_site = Counter()
        self.calls = Counter()
        self.peak_cells = 0
        self.active_cells = 0

    def add(self, unit, path, count):
        self.totals[unit] += count
        self.phases[self.phase][unit] += count
        if unit == "vector_updates":
            self.at_site[(self.phase, path)] += count

    def allocate(self, n):
        self.active_cells += n
        self.peak_cells = max(self.peak_cells, self.active_cells)

    def report(self, instance, model, trace):
        iterations = Counter((e["procedure"], e["block"]) for e in trace
                             if e["op"] == "while" and e.get("taken"))
        return dict(schema="orproof.cost.v1", computation=model.id, input=input_size(instance, model.encoding),
                    phases=self.phases, calls=dict(self.calls),
                    peak_frames=max((e["depth"] for e in trace), default=0),
                    peak_local_vector_cells=self.peak_cells,
                    loop_iterations=[dict(procedure=p, block=pc, iterations=n)
                                     for (p, pc), n in sorted(iterations.items())],
                    vector_updates=[dict(phase=k, path=p, count=n) for (k, p), n in sorted(self.at_site.items())],
                    complexity="open")
