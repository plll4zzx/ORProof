"""Public symbolic transfer study. Search is untrusted, only frozen Lean audits count."""
import argparse
import itertools
from pathlib import Path
import re
import time

from checks import freeze
from core.math import identity
from formal import kernel
from tests.p7.research_matrix import check, save
from tests.p7.unweighted import PIN, ROOT

GOALS = ROOT / "library/p7/ExtensionGoals.lean"
BRIDGE = kernel.ROOT / "bridge"
SCHEMA = "orproof.m4.extensions.v1"
SIZES = (1000, 10000, 100000)
HOLE = "  -- search"


def binders(context, sort):
    return [v for group in re.findall(r"\(([a-z ]+) : " + sort + r"\)", context)
            for v in group.split()]


def expressions(context, sort):
    """Depth-bounded term grammar. Never inspect a task label or reveal future binders."""
    atoms = binders(context, sort)
    yield "0"
    yield from atoms
    for x, y in itertools.permutations(atoms, 2):
        for op in ("min {} {}", "{} - {}", "max 0 ({} - {})", "2 * ({} - {})"):
            yield op.format(x, y)


def proposals(statement, definitions):
    before, exists, after = statement.partition("∃ ")
    witness = re.match(r"\w+ : ([ℤℝℕ]),", after)
    candidates = expressions(before, witness[1]) if exists and witness and "¬" not in before else [None]
    if "ℝ" in statement or "ℚ" in statement:
        methods = ["nlinarith"] if witness else ["norm_num", "nlinarith"]
        for hyp in re.findall(r"\((\w+) : [^()]*∨[^()]*\)", before):
            methods.append(f"rcases {hyp} with h₁ | h₂ <;> nlinarith")
        # Generate square certificates from monomials, including lifted variables.
        terms = binders(before, "ℝ")
        universal = re.findall(r"∀ (\w+) : ℝ,", statement)
        lifted = [v+"^2" for v in terms if v+"^4" in statement]
        if lifted:
            methods += [f"nlinarith [sq_nonneg ({x} - {y})]" for x in lifted for y in terms]
        if universal and terms:
            methods.append("(first | nlinarith | rename_i " + " ".join(universal) + "; nlinarith [" + ", ".join(
                f"sq_nonneg ({a} - {b})" for a, b in itertools.product(terms, universal)) + "])")
        if " * (" in statement:
            methods.append("apply mul_nonneg <;> first | assumption | apply sq_nonneg")
    else:
        methods = ["omega"]
        for symbol in definitions:
            if symbol+" " in statement:
                methods.append(f"(try norm_num [{symbol}] at *) <;> omega")
                methods.append(f"(try simp only [{symbol}] at *) <;> (try split_ifs at *) <;> omega")
        if statement.startswith(":") and "∀" not in statement and "∃" not in statement:
            yield None, "decide +kernel"
    for expr in candidates:
        for method in methods:
            yield expr, "(repeat' (first | apply And.intro | intro)) <;> " + method


def prove(expr, tactic):
    return (f"refine ⟨{expr}, ?_⟩; " if expr else "") + tactic


def render(text, selected=None):
    blocks = re.split(r"(?m)^theorem ", text)
    definitions = re.findall(r"(?m)^def (\w+) ", blocks[0])
    source, options, names = [blocks[0]], {}, []
    for block in blocks[1:]:
        name, statement = block.split(" ", 1)
        names.append(name)
        if HOLE in block:
            head = statement.split(" := by")[0]
            choices = list(proposals(head, definitions))
            options[name] = choices
            if selected is None:
                lines = [f'  | (trace "PICK {name} {i}"; {prove(*pair)}; done)'
                         for i, pair in enumerate(choices)]
                proof = "  first\n" + "\n".join(lines + ['  | fail "no proposal"'])
            else:
                expr, tactic = choices[selected[name]]
                if expr:
                    before, after = head.split("∃ ", 1)
                    sort = after.split(",")[0].split(" : ")[1]
                    params = " ".join(binders(before, sort))
                    fn = "choose_" + name
                    source.append(f"def {fn} ({params} : {sort}) : {sort} := {expr}\n\n")
                    expr = fn+" "+params
                    tactic = f"unfold {fn}; " + tactic
                proof = "  " + prove(expr, tactic)
            block = block.replace(HOLE, proof)
        definitions.extend(re.findall(r"(?m)^def (\w+) ", block))
        source.append("theorem " + block)
    source.extend(f"\nrun_cmd ORProof.audit `{name}" for name in names)
    if selected is not None:
        source.extend(f"\n#eval experiment {n}" for n in SIZES)
    return "".join(source)+"\n", names, options


def plan():
    frozen = freeze.verify(expect=PIN)
    check(frozen["status"] == "unchanged", "protected files changed")
    return dict(schema=SCHEMA, baseline=PIN, inventory=frozen["current"],
                goals=kernel.digest(GOALS.read_text(encoding="utf8")), sizes=list(SIZES),
                evaluation="public", acceptance="open")


def picks(log, options):
    selected = {}
    for name, i in re.findall(r"^PICK (\w+) (\d+)$", log, re.M):
        check(name not in selected and name in options and int(i) < len(options[name]),
              "invalid proof trace")
        selected[name] = int(i)
    check(selected.keys() == options.keys(), "incomplete proof trace")
    return selected


def audit(directory, label, source, names):
    (directory/(label+".lean")).write_text(source, encoding="utf8")
    start = time.monotonic_ns()
    status, axioms, log = kernel.audited_module(BRIDGE, source, names)
    elapsed = time.monotonic_ns()-start
    (directory/(label+".log")).write_text(log, encoding="utf8")
    errors = [line for line in log.splitlines() if "error:" in line]
    check(status == "accepted", f"{label}: {status}, {errors[:4]}, see {directory}/{label}.log")
    return dict(source=kernel.digest(source), axioms=axioms), log, elapsed


def observations(log):
    rows = []
    for line in log.splitlines():
        if line.startswith("SCALE "):
            _, n, arm, cost, build, solve = line.split()
            rows.append(dict(n=int(n), arm=arm, cost=int(cost), build_ns=int(build), solve_ns=int(solve)))
    expected = [(n, a) for n in SIZES for a in ("original", "increment", "blocks")]
    check(sorted((r["n"], r["arm"]) for r in rows) == sorted(expected), "incomplete size study")
    for n in SIZES:
        check(len({r["cost"] for r in rows if r["n"] == n}) == 1, "pricing mismatch")
    return sorted(rows, key=lambda r: (r["n"], r["arm"]))


def run(pin, directory, expect=None):
    manifest = plan()
    check(pin == identity(SCHEMA, manifest), "plan drift")
    directory.mkdir(parents=True, exist_ok=False)
    save(directory/"plan.json", manifest)
    version = kernel.build(kernel.ROOT)
    text = GOALS.read_text(encoding="utf8")
    check(kernel.digest(text) == manifest["goals"], "goal drift")
    probe, names, options = render(text)
    search, trace, search_ns = audit(directory, "Search", probe, names)
    selected = picks(trace, options)
    final, declarations, _ = render(text, selected)
    check(declarations == names, "declaration drift")
    proof, log, proof_ns = audit(directory, "Proof", final, names)
    rows = observations(log)
    save(directory/"resources.json", dict(search_ns=search_ns, replay_ns=proof_ns, rows=rows))
    report = dict(plan=pin, version=version, search=search, proof=proof,
                  choices={name:dict(index=i, witness=options[name][i][0], tactic=options[name][i][1])
                           for name, i in selected.items()},
                  prices=[(r["n"], r["cost"]) for r in rows if r["arm"] == "original"])
    check(plan() == manifest, "source drift")
    save(directory/"report.json", report)
    receipt = identity(SCHEMA+".report", report)
    check(expect is None or receipt == expect, "receipt mismatch")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--expect")
    args = parser.parse_args()
    if not any(vars(args).values()):
        print(identity(SCHEMA, plan()))
    elif args.plan and args.output:
        print(run(args.plan, args.output, args.expect))
    else:
        parser.error("supply both --plan and --output")
