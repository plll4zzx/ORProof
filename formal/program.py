"""Closed F0 surface syntax, translation and independent diagnostic interpreter."""
import json
from pathlib import Path

GUARDS = {"i < n": ".lt", "i <= n": ".le", "false": ".never"}
ATOMS = {"i": ".cursor", "acc": ".acc", "xs[i]": ".item"}
POST = {"sum": ".sum", "length": ".length"}
INPUTS = [[], [0], [1], [3, 0], [2, 5, 1], [2**64, 1], list(range(16))]


class Invalid(ValueError):
    def __init__(self, path, reason):
        self.path = path
        super().__init__(reason)


def read(path: Path, root):
    class Pairs(list):
        pass

    def convert(node, loc):
        if isinstance(node, Pairs):
            result = {}
            for key, value in node:
                if key in result:
                    raise Invalid(loc + "/" + key, "duplicate key")
                result[key] = convert(value, loc + "/" + key)
            return result
        if isinstance(node, list):
            return [convert(v, f"{loc}/{i}") for i, v in enumerate(node)]
        return node

    try:
        return convert(json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=Pairs), root)
    except (ValueError, OSError, RecursionError) as exc:
        if isinstance(exc, Invalid):
            raise
        raise Invalid(root, str(exc)) from exc


def fields(obj, path, *keys):
    if not isinstance(obj, dict):
        raise Invalid(path, "expected object")
    for key in keys:
        if key not in obj:
            raise Invalid(path + "/" + key, "missing field")
    for key in obj:
        if key not in keys:
            raise Invalid(path + "/" + key, "unknown field")


def select(node, choices, path):
    if type(node) is not str or node not in choices:
        raise Invalid(path, "expected one of " + ", ".join(choices))
    return choices[node]


def expr(node, path, depth=0):
    if depth > 32:
        raise Invalid(path, "expression too deep")
    if type(node) is int and 0 <= node < 2**64:
        return f"(.lit {node})"
    if isinstance(node, list) and len(node) == 3 and node[0] == "+":
        left = expr(node[1], path + "/1", depth + 1)
        right = expr(node[2], path + "/2", depth + 1)
        return f"(.add {left} {right})"
    if isinstance(node, str):
        return select(node, ATOMS, path)
    raise Invalid(path, "expected natural literal below 2^64, state read or addition")


def translate(p, c):
    fields(p, "/program", "schema", "while", "update", "return")
    fields(c, "/contract", "schema", "ensures")
    for obj, kind in [(p, "program"), (c, "contract")]:
        if obj["schema"] != f"orproof.f0.{kind}.v1":
            raise Invalid(f"/{kind}/schema", "unsupported schema")
    fields(p["update"], "/program/update", "i", "acc")
    guard = select(p["while"], GUARDS, "/program/while")
    cursor = expr(p["update"]["i"], "/program/update/i")
    acc = expr(p["update"]["acc"], "/program/update/acc")
    result = expr(p["return"], "/program/return")
    return f"⟨{guard}, {cursor}, {acc}, {result}⟩", select(c["ensures"], POST, "/contract/ensures")


def execute(p, c, xs):
    """Run with Lean's step budget. Report the first broken proof obligation."""
    i, acc, n = 0, 0, len(xs)
    expected = sum(xs) if c["ensures"] == "sum" else n
    issue = None

    def evaluate(e):
        if isinstance(e, list):
            return evaluate(e[1]) + evaluate(e[2])
        if e == "xs[i]":
            return xs[i]
        if e == "acc":
            return acc
        return i if e == "i" else e

    def fail(path, goal, **detail):
        return dict(path=path, goal=goal, xs=xs, i=i, acc=acc, **detail)

    for _ in range(n + 1):
        guard = {"i < n": i < n, "i <= n": i <= n, "false": False}[p["while"]]
        if not guard:
            try:
                value = evaluate(p["return"])
            except IndexError:
                return "fault", issue or fail("/program/return", "defined")
            if value != expected:
                path = ("/program/while" if i < n else "/contract/ensures"
                        if c["ensures"] != "sum" else "/program/return")
                issue = issue or fail(path, "postcondition", actual=value, expected=expected)
            return f"done:{value}", issue
        if i >= n:
            issue = issue or fail("/program/while", "index_in_bounds")
        try:
            j, b = (evaluate(p["update"][key]) for key in ("i", "acc"))
        except IndexError:
            return "fault", issue
        if not i < j <= n:
            issue = issue or fail("/program/update/i", "strict_progress_and_bound", next_i=j)
        elif b != sum(xs[:j]):
            issue = issue or fail("/program/update/acc", "prefix_sum", actual=b, expected=sum(xs[:j]))
        i, acc = j, b
    return f"next:{i}:{acc}", issue
