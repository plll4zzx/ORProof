"""Propose inverse facts for guarded writes on a row-major array.

This search is deliberately untrusted. All proposals become conjunctions at
loop entry, at the symbolic head and on *every* back edge. A matching guard
need not dominate the store, and another store can invalidate the proposal.
The caller must discard the whole strengthened pass unless every goal closes.
"""
from core.math import Diagnostic
from formal.local_goals import Array, Context, Generator, integer


def names(term):
    if term.op == "global":
        return {term.value}
    return set().union(*(names(a) for a in term.args))


def coordinates(term):
    if term is None or term.op != "+" or term.args[0].op != "*":
        return None
    row, width = term.args[0].args
    col = term.args[1]
    if row.op == col.op == "global" and row.value != col.value:
        return row.value, width, col.value
    return None


def proposals(proc, inputs):
    """The address suggests how to abstract two variables in a predicate."""
    immutable = inputs | {k for k, _, mutable in proc.layout if not mutable}
    guards = []
    for b in proc.blocks:
        if b.op == "if" and b.args[0].op in ("<", "<=", "=="):
            guards.append((b, names(b.args[0])))
    found = []
    for step in proc.blocks:
        if step.op != "update":
            continue
        for slot, index, marker in step.args:
            address = coordinates(index)
            if not address or marker.op != "literal" or type(marker.value) is not int:
                continue
            row, width, col = address
            if not names(width) <= immutable:
                continue
            for guard, refs in guards:
                # Other local slots are not stable predicates of the address.
                if not {row, col} <= refs or not refs <= inputs | {row, col}:
                    continue
                found.append((slot, row, width, col, marker.value, guard, step))
                if len(found) >= 8:
                    return found
    return found


class ArrayGenerator(Generator):
    def __init__(self, current, graph):
        super().__init__(current, graph)
        inputs = {x.name for x in self.model.params}
        self.rules = {p.name:proposals(p, inputs) for p in self.program.procedures}
        self.facts = []
        self.reads = {}

    def element_limits(self, ctx, invariants):
        goals = super().element_limits(ctx, invariants)
        for slot, row, width, col, marker, guard, step in self.rules[self.proc.name]:
            array = ctx.env.get(slot)
            if not isinstance(array, Array) or not names(width) <= ctx.env.keys():
                continue
            # The predicate is on arbitrary total extensions of the inputs.
            # Source reads still generate their own bounds obligations.
            local = Context()
            stride = local.expr(width, ctx.env)
            if local.checks:
                continue
            pred = local.expr(guard.args[0], {**self.inputs, row:"gr", col:"gc"})
            formula = (f"ORProof.GridFacts.Marked {array.function} {stride} {integer(marker)} "
                       f"(fun gr gc => {pred})")
            if len(formula) > 16384:
                raise Diagnostic("E_BUDGET", step.path, "bounded array predicate", len(formula))
            ctx.uses.update((guard.path+"#step", step.path+"#step"))
            if formula not in goals:
                goals.append(formula)
            item = dict(procedure=self.proc.name, slot=slot, width=stride, marker=marker,
                        predicate=pred, guard=guard.path, write=step.path)
            if item not in self.facts:
                self.facts.append(item)
        return goals

    def emit(self, ctx, b, rule, conclusions=(), *, parent=None):
        count = len(self.nodes)
        super().emit(ctx, b, rule, conclusions, parent=parent)
        if len(self.nodes) == count:
            return
        node = self.nodes[-1]
        if "ORProof.GridFacts.Marked" not in node["proposition"]:
            return
        facts = [i for i,x in enumerate(ctx.assumptions) if x.startswith("ORProof.GridFacts.Marked")]
        equalities = [i for i,x in enumerate(ctx.assumptions) if " = " in x and " * " in x]
        self.reads[node["site"]] = [(f,h) for f in facts for h in equalities][-12:]


def tactic(node, reads):
    """Specialization uses Lean unification, including the array and its stride."""
    lines = ["by", "  try dsimp only at *", "  try omega"]
    for k,(i,n,w) in enumerate(node["strides"]):
        lines.append(f"  try have row{k} := strideBounds {i} {n} {w} (by omega) (by omega) (by omega)")
    for f,h in reads:
        lines.append(f"  try have cell{f}_{h} := ORProof.GridFacts.read h{f} h{h} (by omega) (by omega)")
    lines.extend(["  repeat' apply And.intro", "  all_goals first",
                  "    | assumption", "    | omega",
                  "    | apply ORProof.GridFacts.initial; omega",
                  "    | apply ORProof.GridFacts.clear <;> first | assumption | omega",
                  "    | apply ORProof.GridFacts.write <;> first | assumption | (intros; omega)"])
    return "\n".join(lines)
