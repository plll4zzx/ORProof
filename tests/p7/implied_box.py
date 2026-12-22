"""Propose and replay nonnegative integer search boxes for exact sparse forms.

Search is untrusted. Replay builds a statement from the source projection,
checking the witness, row combination, and any ray in the Lean kernel.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from math import gcd, lcm
from pathlib import Path

from checks.freeze import verify
from core.math import fields, identity, load
from core.mps import fingerprint
from formal import kernel
from tests.p7.miplib import PIN, REGISTRATION, check_replay, inputs, unpack
from tests.p7.miplib_index import ROOT
from tests.p7.sparse_rows import demand, read, scale

LIBS = ("SparseScale", "ImpliedBox", "SparseInput")


@dataclass(frozen=True)
class Problem:
    n: int
    cost: tuple
    rows: list
    raw: bytes
    layout: tuple

    @property
    def source(self):
        return fingerprint(self.raw)

    @property
    def key(self):
        # The proposal identifies the same numeric model and original bytes as v1.
        return identity("nonnegative.integer.min", dict(n=self.n, cost=self.cost, rows=self.rows,
                                                        source=self.source))


def project(raw):
    demand(type(raw) is bytes and raw.isascii() and len(raw) <= 65536, "64 KiB ASCII MPS")
    columns, bounds, rows = read(raw)
    title = next(s.split()[1] for s in raw.decode("ascii").splitlines() if s.strip() and not s.startswith("*"))
    objective = next(name for name, (kind, _) in rows.items() if kind == "N")
    layout = (title, [(name, flag, bounds.get(name) == ("UP", "1"))
                      for name, (_, flag) in columns.items()], objective,
              [(name, kind) for name, (kind, _) in rows.items() if kind != "N"])
    constraints = []
    for kind, terms in rows.values():
        if kind == "N":
            cost = scale(terms)
        if kind in ("L", "E"):
            constraints.append(scale(terms))
        if kind in ("G", "E"):
            constraints.append(scale({j: -a for j, a in terms.items()}))
    for name, (j, marked) in columns.items():
        bound = bounds.get(name)
        demand(bound == ("LI", "0") or (bound == ("UP", "1") and marked),
               "requires nonnegative integer columns")
        if bound == ("UP", "1"):
            constraints.append(scale({0: -1, j: 1}))
    demand(columns and constraints, "nonempty model")
    return Problem(len(columns), cost, constraints, raw, layout)


def dense(n, form):
    result = [0]*(n+1)
    for j, _, _, a in form[1]:
        result[j] += a
    return result


def search(p, timeout_ms=5000):
    import z3

    rows = [dense(p.n, f) for f in p.rows]
    cost = dense(p.n, p.cost)

    def solve(vector, conditions, logic):
        solver = z3.SolverFor(logic)
        solver.set(timeout=timeout_ms)
        solver.add([v >= 0 for v in vector]+conditions)
        if solver.check() != z3.sat:
            return None
        m = solver.model()
        return [m.eval(v, model_completion=True) for v in vector]

    def point(direction):
        x = [z3.Int(f"x{j}") for j in range(p.n)]
        tests = [z3.Sum([a*v for a, v in zip(row[1:], x) if a]) <= (0 if direction else -row[0])
                 for row in rows]
        if direction:
            tests.append(z3.Sum(x) > 0)
        result = solve(x, tests, "QF_LIA")
        return [v.as_long() for v in result] if result else None

    incumbent = point(False)
    demand(incumbent is not None, "no incumbent, keep domain open")
    value = sum(a*v for a, v in zip(cost, [1]+incumbent))
    for cut in (False, True):
        matrix = rows+[cost] if cut else rows
        w = [z3.Real(f"w{i}") for i in range(len(matrix))]
        result = solve(w, [z3.Sum([v*r[j] for r, v in zip(matrix, w) if r[j]]) >= 1
                           for j in range(1, p.n+1)], "QF_LRA")
        if not result:
            continue
        weights = [v.as_fraction() for v in result]
        unit = lcm(*(v.denominator for v in weights))
        ws = [int(v*unit) for v in weights]
        factor = gcd(*ws)
        ws = [v//factor for v in ws]
        total = [sum(v*a for v, a in zip(ws, col)) for col in zip(*matrix)]
        price = ws.pop() if cut else 0
        rhs = price*value-total[0]
        upper = [rhs//a for a in total[1:]]
        ray = point(True) if price else None
        return dict(problem=p.key, incumbent=incumbent, weights=ws, price=price, upper=upper,
                    ray=ray, coordinate=next((j for j, a in enumerate(ray or []) if a), None))
    raise ValueError("no positive aggregate, keep domain open")


def correspondence(p):
    def literal(s):
        demand(type(s) is str and s.isascii() and all(32 <= ord(c) < 127 or c in "\r\n" for c in s),
               "printable ASCII with line endings")
        return json.dumps(s, ensure_ascii=True)

    def boolean(b):
        demand(type(b) is bool, "column flag")
        return "true" if b else "false"

    title, cols, objective, rows = p.layout
    variables = ",".join(f"({literal(n)},{boolean(i)},{boolean(b)})" for n, i, b in cols)
    rules = ",".join(f"({literal(n)},{literal(k)})" for n, k in rows)
    return [
        "open ORProof.SparseInput",
        f"def original : Source := readSparseMps {literal(p.raw.decode('ascii'))}",
        "theorem sameLayout : layout original =",
        f"    ({literal(title)}, [{variables}], {literal(objective)}, [{rules}]) := rfl",
        "theorem sameProjection : lower original = model := rfl",
        "theorem sameDomain (x : Point) : allowed original x ↔ feasible model x :=",
        "  correspondence sameProjection x",
    ]


def emit(p, proof):
    fields(proof, "/proposal", ("problem", "incumbent", "weights", "price", "upper", "ray", "coordinate"))
    demand(proof["problem"] == p.key, "wrong problem")

    def integer(v):
        demand(type(v) is int and v.bit_length() <= 4096, "integer literal")
        return str(v)

    def natural(v):
        lit = integer(v)
        demand(v >= 0, "negative natural")
        return lit

    def vector(items, size):
        demand(type(items) is list and len(items) == size, "vector length")
        return "["+",".join(map(natural, items))+"]"

    def form(f):
        s, terms = f
        entries = [f"({natural(j)},{integer(n)},{integer(d)},{integer(a)})" for j, n, d, a in terms]
        return f"({integer(s)},["+",".join(entries)+"])"

    v, ray, coord = proof["incumbent"], proof["ray"], proof["coordinate"]
    point = vector(v, p.n)
    weights = vector(proof["weights"], len(p.rows))
    price = natural(proof["price"])
    upper = vector(proof["upper"], p.n)
    value = sum(a*x for a, x in zip(dense(p.n, p.cost), [1]+v))
    actual = Fraction(value, p.cost[0])
    rows = ",".join(map(form, p.rows))
    code = [
        "open ORProof.SparseScale ORProof.ImpliedBox",
        "set_option maxRecDepth 16000",
        "set_option maxHeartbeats 16000000",
        f"def model : Model := ⟨{natural(p.n)}, {form(p.cost)}, [{rows}]⟩",
        *correspondence(p),
        f"def z : Point := vec 1 {point}",
        f"def cert : Certificate := ⟨{weights}, {price}, {upper}⟩",
        "theorem checked : valid model = true := by decide +kernel",
        "theorem incumbent : feasible model z := witness checked (by decide +kernel)",
        f"theorem cost : cleared z model.cost.2 = {integer(value)} := by decide +kernel",
        f"theorem restored : numerator z model.cost.2 * {integer(actual.denominator)} =",
        f"    denom model.cost.2 * ({integer(actual.numerator)}) :=",
        "  originalCost checked (by decide +kernel)",
        "theorem aggregate : accepts model z cert = true := by decide +kernel",
        "theorem finiteVector {x : Point} (h : feasible model x)",
        "    (scope : cert.price = 0 ∨ betterEq model x z) :",
        "    ∃ v : List Nat, v.length = model.n ∧ inside cert.upper (vec 1 v) ∧ feasible model (vec 1 v) ∧",
        "      (∀ j, j ≤ model.n → vec 1 v j = x j) ∧",
        "      numerator (vec 1 v) model.cost.2 = numerator x model.cost.2 :=",
        "  represent checked aggregate h scope",
        "theorem sameOptima (x : Point) : optimal model (fun _ => True) x ↔",
        "    optimal model (inside cert.upper) x := preserve checked aggregate incumbent x",
        "theorem finiteOptima (x : Point) : optimal model (fun _ => True) x ↔",
        "    finiteBest model cert.upper x := transfer checked aggregate incumbent x",
        "theorem originalPoint : allowed original z := (sameDomain z).mpr incumbent",
        f"theorem originalValue : numerator z original.cost.2 * {integer(actual.denominator)} =",
        f"    denom original.cost.2 * ({integer(actual.numerator)}) := restored",
        "theorem originalOptima (x : Point) : best original x ↔ finiteBest model cert.upper x :=",
        "  (originalBest sameProjection x).trans (finiteOptima x)",
    ]
    names = ["sameLayout", "sameProjection", "sameDomain", "checked", "incumbent", "cost",
             "restored", "aggregate", "finiteVector", "sameOptima", "finiteOptima",
             "originalPoint", "originalValue", "originalOptima"]
    if proof["price"]:
        code += ["theorem cutoffBox {x : Point} (h : feasible model x) (c : betterEq model x z) :",
                 "    inside cert.upper x := bounded checked aggregate h (.inr c)",
                 "theorem sourceBox {x : Point} (h : allowed original x)",
                 "    (c : numerator x original.cost.2 ≤ numerator z original.cost.2) :",
                 "    inside cert.upper x := cutoffBox ((sameDomain x).mp h) c"]
        names.append("cutoffBox")
    else:
        code += ["theorem globalBox {x : Point} (h : feasible model x) :",
                 "    inside cert.upper x := bounded checked aggregate h (.inl rfl)",
                 "theorem sourceBox {x : Point} (h : allowed original x) :",
                 "    inside cert.upper x := globalBox ((sameDomain x).mp h)"]
        names.append("globalBox")
    names.append("sourceBox")
    if ray is not None:
        code += [f"def direction : List Nat := {vector(ray, p.n)}",
                 f"theorem noUpper (k : Nat) : ∃ y, feasible model y ∧ (k : Int) < y ({natural(coord)}+1) :=",
                 f"  escapes (v := direction) (j := {natural(coord)}) checked incumbent",
                 "    (by decide +kernel) (by decide +kernel) k",
                 f"theorem sourceRay (k : Nat) : ∃ y, allowed original y ∧ (k : Int) < y ({natural(coord)}+1) := by",
                 "  obtain ⟨y, hy, le⟩ := noUpper k",
                 "  exact ⟨y, (sameDomain y).mpr hy, le⟩"]
        names.extend(["noUpper", "sourceRay"])
    else:
        demand(coord is None, "missing direction")
    return code, names, actual


def audit(p, proof):
    code, names, value = emit(p, proof)
    library = {k: (ROOT/f"library/p7/{k}.lean").read_text(encoding="utf8") for k in LIBS}
    source = "\n".join(["import Lean", *library.values(), *code]+[
        f"run_cmd ORProof.audit `{k}" for k in names])+"\n"
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status != "accepted":
        raise RuntimeError(status+" "+log[:700])
    return dict(problem=p.key, source=p.source, layout=identity("mps.layout", p.layout),
                proposal=identity("box.proposal", proof),
                libraries={k: kernel.digest(v) for k, v in library.items()}, module=kernel.digest(source),
                axioms=axioms, scope="no_worse_than_incumbent" if proof["price"] else "all_feasible",
                cost=[value.numerator, value.denominator], upper=proof["upper"],
                unbounded_column=None if proof["ray"] is None else proof["coordinate"]+1)


def problems(directory):
    # The pre-registered stratum is fixed before looking for certificates.
    return {r["name"]: project(unpack(directory, entry)) for r, entry in inputs(directory)
            if not r["continuous"] and r["integers"]}


def run(directory, proposals):
    frozen = verify(expect=PIN)
    demand(frozen["status"] == "unchanged", "source drift")
    cases = problems(directory)
    demand(cases and type(proposals) is dict and cases.keys() == proposals.keys(), "incomplete batch")
    version = kernel.build(kernel.ROOT)
    results = {name: audit(p, proposals[name]) for name, p in cases.items()}
    demand(frozen["current"] == verify(expect=PIN)["current"], "source changed during run")
    report = dict(schema="orproof.dev.implied_box.v2", source=frozen["current"], registration=REGISTRATION,
                  toolchain=version, baseline=PIN, results=results,
                  trust=dict(mps_projection="independent_lean_decode_and_proved_lowering",
                             trusted="host_bytes_module_generation_and_lean_decoder",
                             semantics="lean_nonnegative_integer_minimization",
                             solver="proposal_only", attained_optimum="open", production="open"))
    report["id"] = identity("implied.box.batch", report)
    return report


def save(path, data):
    with path.open("x", encoding="utf8") as f:
        json.dump(data, f, indent=2)
        f.write("\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--propose", type=Path)
    mode.add_argument("--replay", type=Path)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--save", type=Path)
    output.add_argument("--expect", type=Path)
    args = parser.parse_args()
    if args.propose:
        proposals = {name: search(p) for name, p in problems(args.directory).items()}
        save(args.propose, proposals)
    else:
        proposals = load(args.replay)
    report = run(args.directory, proposals)
    if args.expect:
        check_replay(report, load(args.expect))
    if args.save:
        save(args.save, report)
    print(json.dumps(dict(id=report["id"], source=report["source"],
                          scopes={k: v["scope"] for k, v in report["results"].items()})))


if __name__ == "__main__":
    main()
