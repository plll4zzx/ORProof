"""Strict integer MPS input. All numbers stay integral, including the objective offset."""
from hashlib import sha256
import json
import re

from core.math import Diagnostic
from core.semantics import lower_witness, reify, require


def parse(raw):
    if type(raw) is not bytes or len(raw) > 65536 or not raw.isascii():
        raise Diagnostic("E_MPS", "/", "at most 64 KiB ASCII", "invalid input")
    rows, columns, rhs, bounds = {}, {}, {}, {}
    integer = set()
    sections = iter(("NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"))
    expected, section, direction = next(sections), None, "minimize"
    obj = vector = group = None
    marked = False

    def check(ok, want):
        if not ok:
            raise Diagnostic("E_MPS", f"/lines/{line}", want, tokens[:6])

    def label(x):
        check(re.fullmatch("[A-Za-z_][A-Za-z0-9_]{0,47}", x), "identifier")
        return x

    def number(x):
        check(re.fullmatch("-?[0-9]{1,13}", x) and abs(int(x)) <= 10**12, "exact bounded integer")
        return int(x)

    def insert(target, key, value):
        check(key not in target, "unique entry")
        target[key] = value

    for line, text in enumerate(raw.decode("ascii").replace("\r\n", "\n").split("\n"), 1):
        tokens = text.split()
        check(all(32 <= ord(c) <= 126 for c in text), "printable ASCII with LF or CRLF")
        check(not re.match(r"^\* *(?:OBJ)?SENSE\b", text, re.I), "explicit OBJSENSE section")
        if not tokens or text.startswith("*"):
            continue
        head, *args = tokens
        if not text.startswith(" "):
            if head == "OBJSENSE" and section == "NAME" and not args:
                section = "OBJSENSE"
                continue
            check(head == expected and section != "OBJSENSE", f"section {expected}")
            if head == "NAME":
                check(len(args) == 1, "one model name")
                label(args[0])
            else:
                check(not args, "header without arguments")
            check(not marked, "INTEND before section change")
            section, expected = head, next(sections, None)
            continue
        if section == "OBJSENSE":
            check(tokens in (["MAX"], ["MIN"]), "MIN or MAX")
            direction = "maximize" if head == "MAX" else "minimize"
            section = "SENSE"
        elif section == "ROWS":
            check(len(args) == 1 and head in ("N", "L", "G", "E"), "N, L, G or E row")
            name = label(args[0])
            insert(rows, name, head)
            if head == "N":
                check(obj is None, "one objective")
                obj = name
        elif section in ("COLUMNS", "RHS"):
            label(head)
            if section == "COLUMNS" and args[:1] == ["'MARKER'"]:
                check(args[1:] == (["'INTEND'"] if marked else ["'INTORG'"]), "balanced markers")
                marked = not marked
                continue
            check(len(args) in (2, 4), "one or two row/value pairs")
            if section == "RHS":
                check(vector in (None, head), "single RHS vector")
                vector, target = head, rhs
            else:
                if head in columns:
                    check(next(reversed(columns)) == head and marked == (head in integer),
                          "contiguous column with fixed type")
                elif marked:
                    integer.add(head)
                target = columns.setdefault(head, {})
            for name, value in zip(args[::2], args[1::2]):
                check(name in rows, "declared row")
                insert(target, name, number(value))
        elif section == "BOUNDS":
            check((head == "BV" and len(args) == 2) or
                  (head in ("LO", "UP", "FX") and len(args) == 3), "BV, LO, UP or FX bound")
            key, name = args[:2]
            check(name in columns and group in (None, key), "declared column and single bound set")
            group = label(key)
            entry = bounds.setdefault(name, {})
            if head == "BV":
                integer.add(name)
            value = 1 if head == "BV" else number(args[2])
            if head != "UP":
                insert(entry, "lo", 0 if head == "BV" else value)
            if head != "LO":
                insert(entry, "hi", value)
        else:
            check(False, "record inside a valid section")

    check(section == "ENDATA" and obj is not None, "complete model with objective")
    check(0 < len(columns) <= 64 and 1 < len(rows) <= 65, "1..64 variables and 1..64 constraints")
    variables = []
    for name in columns:
        entry = bounds.get(name, {})
        if name not in integer or "hi" not in entry or entry["hi"] < entry.get("lo", 0):
            raise Diagnostic("E_MPS", "/variables/"+name, "integer with ordered finite bounds", entry)
        variables.append(dict(name=name, lo=entry.get("lo", 0), hi=entry["hi"]))

    def coefficients(r):
        return [values.get(r, 0) for values in columns.values()]

    rules = []
    for name, kind in rows.items():
        if kind != "N":
            for sense in {"L": ["le"], "G": ["ge"], "E": ["le", "ge"]}[kind]:
                rule = name+"_"+sense if kind == "E" else name
                rules.append(dict(rule=rule, sense=sense, coefficients=coefficients(name), rhs=rhs.get(name, 0)))
    return dict(schema="orproof.fixed.v1", unit="mps", quantifier="fixed_all", coverage="complete",
                guarantee="feasible", variables=variables, direction=direction,
                scenarios=[dict(name="base", rows=rules)], objective=coefficients(obj), constant=-rhs.get(obj, 0))


def translate(raw, candidate=None):
    """Compare every field, including redundant rows and coefficients at zero-valued columns."""
    data = parse(raw)
    ir = lower_witness(json.dumps(data, separators=(",", ":")).encode() if candidate is None else candidate)
    view = reify(ir)
    for key in data:
        require(view[key] == data[key], "/"+key, data[key], view[key])
    return ir


def fingerprint(raw):
    return sha256(raw).hexdigest()
