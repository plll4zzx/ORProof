"""Replay exact consequences of host-supplied affine rows. All slacks are >= 0."""
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from core.math import Diagnostic, canonical, fields, identity, scalar

SCHEMA = "orproof.linear-bound.v1"


@dataclass(frozen=True)
class Row:
    name: str
    terms: tuple
    constant: Fraction
    origin: dict

    @classmethod
    def make(cls, name, terms, constant, origin):
        if not origin:
            raise Diagnostic("E_ORIGIN", "/rows/"+name, "nonempty source", origin)
        coeff = tuple((key, scalar("Rat", v, "/terms/"+key)) for key, v in sorted(terms.items()))
        return cls(name, tuple((k, v) for k, v in coeff if v), scalar("Rat", constant, "/constant"), origin)

    def record(self):
        return dict(name=self.name, terms={k: canonical(v) for k, v in self.terms},
                    constant=canonical(self.constant), origin=self.origin)

    @property
    def denominator(self):
        return lcm(self.constant.denominator, *(v.denominator for _, v in self.terms))

    def evaluate(self, values):
        return self.constant + sum(v*values[k] for k, v in self.terms)


@dataclass(frozen=True)
class Branch:
    name: str
    variables: tuple
    rows: tuple
    goal: Row

    def __post_init__(self):
        if len(set(r.name for r in self.rows)) != len(self.rows):
            raise Diagnostic("E_DUPLICATE", "/rows", "distinct row names", self.name)
        for row in (*self.rows, self.goal):
            if not all(k in self.variables for k, _ in row.terms):
                raise Diagnostic("E_UNBOUND", "/rows/"+row.name, self.variables, row.record())

    def record(self):
        return dict(branch=self.name, variables=list(self.variables), orientation="nonnegative",
                    rows=[r.record() for r in self.rows], goal=self.goal.record())

    def propose(self, model, weights):
        if not set(weights) <= {r.name for r in self.rows}:
            raise Diagnostic("E_REFERENCE", "/weights", "declared rows", list(weights))
        return dict(schema=SCHEMA, model=model, branch=self.record(),
                    multipliers={r.name: canonical(weights.get(r.name, 0)) for r in self.rows})

    def check(self, model, saved):
        path = "/bounds/"+self.name
        fields(saved, path, ("schema", "model", "branch", "multipliers"))
        if saved["schema"] != SCHEMA or saved["model"] != model:
            raise Diagnostic("E_SCOPE", path, model, saved["model"])
        if identity("branch", saved["branch"]) != identity("branch", self.record()):
            raise Diagnostic("E_ROW", path+"/branch", "original rows, origins and target", "mismatch")
        weights = saved["multipliers"]
        fields(weights, path+"/multipliers", (r.name for r in self.rows))
        coeff = {k: Fraction(0) for k in self.variables}
        constant = Fraction(0)
        values = []
        for row in self.rows:
            loc = path+"/multipliers/"+row.name
            weight = scalar("Rat", weights[row.name], loc)
            if weight < 0:
                raise Diagnostic("E_SIGN", loc, "nonnegative", canonical(weight))
            constant += weight*row.constant
            for key, value in row.terms:
                coeff[key] += weight*value
            values.append(weight)
        actual = Row.make("sum", coeff, constant, dict(rule="linear_combination"))
        if (actual.terms, actual.constant) != (self.goal.terms, self.goal.constant):
            raise Diagnostic("E_COMBINATION", path, self.goal.record(), actual.record())
        # If row i is cleared by d_i, multiply it by S * weight_i / d_i.
        factors = [w/r.denominator for w, r in zip(values, self.rows)]
        scale = lcm(self.goal.denominator, *(w.denominator for w in factors))
        return dict(branch=self.name, certificate=identity(SCHEMA, saved), scale=scale,
                    weights=[int(w*scale) for w in factors],
                    rows=[r.denominator for r in self.rows], bound=self.goal.record())

    def refine(self, model, row, witness):
        """A derived row may be added only after proving it from the parent rows."""
        proof = Branch(self.name, self.variables, self.rows, row).check(model, witness)
        added = Row(row.name, row.terms, row.constant,
                    dict(parent=model, proof=proof["certificate"], origin=row.origin))
        return Branch(self.name, self.variables, (*self.rows, added), self.goal)
