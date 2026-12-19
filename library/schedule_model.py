"""Finite affine abstraction of the two-stage scheduling CFG, before solving."""
from dataclasses import dataclass
from fractions import Fraction

from core.analysis.linear import Branch, Row
from core.math import Diagnostic, canonical, fields, identity
from formal.kernel import ROOT, digest

VARIABLES = ("base", "a", "b", "q", "z")
SCHEMA = "orproof.analysis-model.v1"
BOUND = "orproof.schedule-bounds.v1"


def threshold(blocks):
    block = blocks["compare"]
    guard = block.args[0]
    if guard.op == "<" and all(t.op == "*" for t in guard.args):
        (k, b), (d, q) = (t.args for t in guard.args)
        if (k.op == d.op == "literal" and k.value > 0 and d.value > 0
                and b.op == "global" and b.value == blocks.slot("bound") and q.op == "at"
                and [t.value for t in q.args] == ["p", blocks.slot("index")]):
            return Fraction(k.value, d.value)
    raise Diagnostic("E_ENCODING", block.path, "positive multiple of B compared with job duration", guard.key())


@dataclass(frozen=True)
class Model:
    subject: dict
    branches: tuple
    refinements: tuple = ()

    def record(self):
        return dict(schema=SCHEMA, subject=self.subject, branches=[b.record() for b in self.branches])

    @property
    def id(self):
        return identity(SCHEMA, self.record())

    def refine(self, tag, row, weights):
        branch = next((b for b in self.branches if b.name == tag), None)
        if branch is None:
            raise Diagnostic("E_BRANCH", "/refinement", "existing branch", tag)
        goal = Branch(tag, VARIABLES, branch.rows, row)
        return self.extend(goal.propose(self.id, weights))

    def extend(self, witness):
        """Reconstruct a refinement from a proof against this exact parent."""
        fields(witness, "/refinement", ("schema", "model", "branch", "multipliers"))
        saved = witness["branch"]
        fields(saved, "/refinement/branch", ("branch", "variables", "orientation", "rows", "goal"))
        spec = saved["goal"]
        fields(spec, "/refinement/goal", ("name", "terms", "constant", "origin"))
        if (type(spec["terms"]) is not dict or type(spec["name"]) is not str or not spec["name"].isidentifier()
                or type(spec["origin"]) is not dict):
            raise Diagnostic("E_ROW", "/refinement/goal", "named affine row with source", spec)
        row = Row.make(spec["name"], spec["terms"], spec["constant"], spec["origin"])
        for i, branch in enumerate(self.branches):
            if branch.name == saved["branch"]:
                changed = branch.refine(self.id, row, witness)
                return Model(self.subject, (*self.branches[:i], changed, *self.branches[i+1:]),
                             (*self.refinements, witness))
        raise Diagnostic("E_BRANCH", "/refinement", "existing branch", saved["branch"])

    def propose(self):
        # This library proposal is replaceable. Replay never asks it to regenerate weights.
        weights = dict(empty=dict(zeroZ=3, base=4), zero=dict(zeroZ=3, base=4),
                       first=dict(left=3, idleA=3, peak=3, base=1),
                       small={k: Fraction(3, 2) for k in ("left", "right", "work", "small")},
                       largeLeft=dict(work=3, right=3, carried=3),
                       largeRight=dict(work=3, left=3, carried=3))
        model = self.id
        return dict(schema=BOUND, model=model, refinements=list(self.refinements),
                    bounds={b.name: b.propose(model, weights[b.name]) for b in self.branches})

    def check(self, certificate):
        fields(certificate, "/certificate", ("schema", "model", "bounds", "refinements"))
        model = self.id
        if (certificate["schema"] != BOUND or certificate["model"] != model
                or identity("refinements", certificate["refinements"]) != identity("refinements", self.refinements)):
            raise Diagnostic("E_SCOPE", "/certificate/model", model, certificate["model"])
        fields(certificate["bounds"], "/bounds", (b.name for b in self.branches))
        return {b.name: b.check(model, certificate["bounds"][b.name]) for b in self.branches}


def derive(program, task, blocks, paths):
    """Instantiate row schemas with typed block locations, scan guard and host ratio."""
    subject = program.bind(task)
    t = threshold(blocks)
    ratio = task.guarantee.amount
    goal = Row.make("quality", dict(base=ratio.numerator, z=-ratio.denominator), 0,
                    dict(guarantee=task.target, task=task.id, reference=task.reference_id))

    def row(name, terms, lemma, *indices, constant=0, parameter=None):
        origins = [dict(block=blocks.roles[i], path=blocks[i].path, op=blocks[i].op) for i in indices]
        source = dict(lemma=lemma, origins=origins)
        if parameter is not None:
            source["parameter"] = dict(axis="base", factor=parameter, guard=blocks["compare"].args[0].id)
        return Row.make(name, terms, constant, source)

    base = row("base", dict(base=1), "Nat", "bound")
    zero = (base, row("zeroB", dict(base=-1), "zeroOK", "bound"), row("zeroZ", dict(z=-1), "zeroOK", "early", "answer"))
    common = (base, row("positive", dict(base=1), "coverageOK", "bound", constant=-1),
              row("peak", dict(base=1, q=-1), "referenceOK", "bound", "position"),
              row("work", dict(base=2, a=-1, b=-1, q=-1), "workOK", "position", "place"),
              row("left", dict(a=1, q=1, z=-1), "choicesOK", "least", "choice", "place"),
              row("right", dict(b=1, q=1, z=-1), "choicesOK", "least", "choice", "place"))
    branches = []
    for path in paths:
        tag = path["branch"]
        if tag in ("empty", "zero"):
            rows = zero
        elif tag == "first":
            rows = (*common, row("idleA", dict(a=-1), "initOK", "load"),
                    row("idleB", dict(b=-1), "initOK", "load"))
        elif tag == "small":
            rows = (*common, row("small", dict(base=t, q=-1), "scanOK", "compare", parameter=1))
        else:
            side = "a" if tag == "largeLeft" else "b"
            rows = (*common,
                    row("large", dict(q=t.denominator, base=-t.numerator), "scanOK", "compare", constant=-1),
                    row("carried", {side: 1, "base": -t}, "firstOK", "compare", "hit", "promote", "place", parameter=-1))
        branches.append(Branch(tag, VARIABLES, rows, goal))
    files = ("ORProof/Performance.lean", "ORProof/Allocation.lean", "ORProof/Analysis.lean",
             "../library/schedule_model.py", "../library/schedule_flow.py", "../core/analysis/flow.py",
             "../library/performance.py", "../core/analysis/linear.py", "linear.py")
    recorded = dict(flow=blocks.record(), analysis=subject.id, task=task.id, program=program.id, selector=subject.selector,
                    actions=task.contract.actions, computation=task.computation.id, reference=task.reference_id,
                    algorithm_class=task.algorithm_class.id, direction=task.contract.problem.direction,
                    threshold=canonical(t), guard=blocks["compare"].args[0].id, domain="Nat", normalization="undivided",
                    violation=task.describe()["violation"], scale=ratio.denominator, paths=paths,
                    relation="ORProof.Performance.relation", coverage="coverageOK", domination="dominationOK",
                    transfer="transferOK", side_goals=subject.goals(),
                    sources={f: digest((ROOT / f).read_text(encoding="utf8")) for f in files})
    return Model(recorded, tuple(branches))
