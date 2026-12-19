"""Translate a closed, integer-only fragment of legacy .orp into the P1 schema."""
import ast
import re

from core.math import Diagnostic, loads
from core.problem import declare


def _unsupported(path, value):
    raise Diagnostic("E_LEGACY_UNSUPPORTED", path, "supported .orp subset", value)


def _expr(node, path):
    def child(part):
        return _expr(part, path)

    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return ["-", 0, child(node.operand)]
    if isinstance(node, ast.Subscript):
        return ["at", child(node.value), child(node.slice)]
    if isinstance(node, ast.BinOp):
        op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(type(node.op))
        if op:
            return [op, child(node.left), child(node.right)]
    if isinstance(node, ast.Compare) and len(node.ops) == 1:
        a, b = child(node.left), child(node.comparators[0])
        if isinstance(node.ops[0], ast.GtE):
            return ["<=", b, a]
        op = {ast.LtE: "<=", ast.Eq: "=="}.get(type(node.ops[0]))
        if op:
            return [op, a, b]
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
        if node.func.id in ("min", "max") and len(node.args) == 2:
            return [node.func.id, *map(child, node.args)]
        if node.func.id == "sum" and len(node.args) == 1:
            gen = node.args[0]
            if isinstance(gen, ast.GeneratorExp) and len(gen.generators) == 1:
                loop = gen.generators[0]
                seq = loop.iter
                if (not loop.ifs and not loop.is_async and isinstance(loop.target, ast.Name)
                        and isinstance(seq, ast.Call) and isinstance(seq.func, ast.Name)
                        and seq.func.id == "range" and len(seq.args) == 1 and not seq.keywords):
                    return ["sum", loop.target.id, child(seq.args[0]), child(gen.elt)]
    _unsupported(f"{path}/{node.col_offset}", type(node).__name__)


def bind(text, data):
    """Preserve literal bindings. A caller cannot overwrite them through instance data."""
    if type(data) is not dict:
        raise Diagnostic("E_TYPE", "/data", "object", type(data).__name__)
    params, decisions, constants, constraints = {}, {}, {}, []
    objective = direction = None
    sizes = set()
    for lineno, raw in enumerate(text.splitlines(), 1):
        line = raw.partition("#")[0].strip()
        if not line:
            continue
        path = f"/legacy/{lineno}"
        param = re.fullmatch(r"param ([A-Za-z]\w*)(?:\[(\w+)\]| = (.+))?", line)
        var = re.fullmatch(r"var ([A-Za-z]\w*)(?:\[(\w+)\])? in (-?\d+)\.\.(-?\d+)", line)
        if param or var:
            name, size = (param or var).group(1, 2)
            if name in decisions or name in params:
                raise Diagnostic("E_DUPLICATE", path, "unique declaration", name)
            if size is not None:
                if size.isdecimal():
                    size = int(size)
                elif params.get(size) == "Int":
                    sizes.add(size)
                else:
                    raise Diagnostic("E_DIMENSION", path, "previous integer parameter", size)
            if var:
                lo, hi = int(var[3]), int(var[4])
                kind = "Nat" if lo >= 0 else "Int"
                decisions[name] = {"type": kind if size is None else ["Vec", size, kind],
                                   "domain": [lo, hi]}
            else:
                if param[3] is not None:
                    if name in data:
                        raise Diagnostic("E_OVERRIDE", "/data/" + name, "fixed parameter", name)
                    value = loads(param[3])
                    if isinstance(value, list) and all(type(v) is int for v in value):
                        size = len(value)
                    elif type(value) is not int:
                        _unsupported(path, "non-integer or nested array")
                    constants[name] = value
                params[name] = "Int" if size is None else ["Vec", size, "Int"]
            continue
        tag, _, body = line.partition(" ")
        if tag not in ("require", "minimize", "maximize"):
            _unsupported(path, tag)
        try:
            expr = _expr(ast.parse(body, mode="eval").body, path)
        except SyntaxError as exc:
            raise Diagnostic("E_SYNTAX", path, "expression", str(exc)) from exc
        if tag == "require":
            constraints.append(expr)
        elif direction is not None:
            raise Diagnostic("E_DUPLICATE", path, "single objective", tag)
        else:
            direction, objective = tag, expr

    for name in sizes:
        params[name] = "Nat"
    model = declare(dict(schema="orproof.problem.v1", params=params, decisions=decisions,
                         constraints=constraints, assumptions=[], direction=direction,
                         objective=objective))
    return model.bind({**constants, **data})
