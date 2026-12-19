"""Exact scalar values and strict decoding shared by the symbolic core."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

SEMANTICS = "orproof.math.v1"
NUMERIC = ("Nat", "Int", "Rat")
SCALARS = (*NUMERIC, "Bool")


class Diagnostic(ValueError):
    def __init__(self, code, path, expected, actual):
        self.code, self.path = code, path
        self.expected, self.actual = expected, actual
        super().__init__(f"{path}: {code}, expected {expected}, got {actual}")

    def record(self):
        return dict(code=self.code, path=self.path, expected=self.expected, actual=self.actual)


def identity(kind, content):
    data = json.dumps([SEMANTICS, kind, content], ensure_ascii=True, separators=(",", ":"),
                      allow_nan=False, sort_keys=True)
    return sha256(data.encode("ascii")).hexdigest()


def loads(text):
    class ObjectPairs(list):
        pass

    def decode(value, path):
        if isinstance(value, ObjectPairs):
            result = {}
            for key, child in value:
                loc = f"{path}/{key.replace('~', '~0').replace('/', '~1')}"
                if key in result:
                    raise Diagnostic("E_DUPLICATE", loc, "unique key", key)
                result[key] = decode(child, loc)
            return result
        if isinstance(value, list):
            return [decode(child, f"{path}/{i}") for i, child in enumerate(value)]
        if type(value) is float:
            raise Diagnostic("E_EXACT", path, "integer or rational pair", str(value))
        return value

    try:
        obj = json.loads(text, object_pairs_hook=ObjectPairs)
    except (ValueError, RecursionError) as exc:
        raise Diagnostic("E_JSON", "", "JSON", str(exc)) from exc
    return decode(obj, "")


def load(path):
    return loads(Path(path).read_text(encoding="utf-8"))


def fields(obj, path, keys):
    if type(obj) is not dict:
        raise Diagnostic("E_TYPE", path, "object", type(obj).__name__)
    keys = tuple(keys)
    for key in keys:
        if key not in obj:
            raise Diagnostic("E_MISSING", f"{path}/{key}", "field", "missing")
    for key in obj:
        if key not in keys:
            raise Diagnostic("E_UNKNOWN", f"{path}/{key}", "declared field", key)


def scalar(kind, value, path):
    if kind == "Bool" and type(value) is bool:
        return value
    if kind in NUMERIC and type(value) is int:
        if kind == "Nat" and value < 0:
            raise Diagnostic("E_RANGE", path, "Nat", value)
        return Fraction(value) if kind == "Rat" else value
    if kind == "Rat" and isinstance(value, Fraction):
        return value
    if kind == "Rat" and type(value) is dict:
        fields(value, path, ("rat",))
        pair = value["rat"]
        if type(pair) is list and len(pair) == 2 and all(type(x) is int for x in pair):
            if not pair[1]:
                raise Diagnostic("E_ZERO", path + "/rat/1", "nonzero denominator", 0)
            return Fraction(*pair)
    raise Diagnostic("E_TYPE", path, kind, type(value).__name__)


def canonical(value):
    if isinstance(value, Fraction):
        return {"rat": [value.numerator, value.denominator]}
    if isinstance(value, (list, tuple)):
        return [canonical(v) for v in value]
    return value
