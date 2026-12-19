"""Small natural-number term encoder. Callers supply proved index and subtraction domains."""
from core.math import Diagnostic


def require(ok, path, expected, value):
    if not ok:
        raise Diagnostic("E_ENCODING", path, expected, str(value))


def expr(term, env, *, reads=(), differences=(), local=False):
    """Never splice user identifiers. A vector read needs an in-scope index witness."""
    op, args, value = term.op, term.args, term.value
    if op == "literal":
        require(type(value) is int and value >= 0, term.path, "natural literal", value)
        return str(value)
    if op == "global":
        require(value in env, term.path, "available slot", value)
        return env[value]
    if op == "local":
        require(local and value == 0, term.path, "current finite index", value)
        return "k"
    if op in ("maximum", "sum"):
        require(not local and args[0].op == "global" and env.get(args[0].value) == "n",
                term.path, "single fold over the input length", op)
        if op == "maximum":
            require(args[2].op == "literal" and args[2].value == 0, term.path, "empty maximum zero", op)
        body = expr(args[1], env, reads=reads, differences=differences, local=True)
        return f"({'sumN' if op == 'sum' else 'peak'} n (fun k => {body}))"
    symbols = {"+": "+", "-": "-", "*": "*", "==": "=", "<": "<", "<=": "≤", "and": "∧", "or": "∨"}
    require(op in symbols or op in ("at", "ceil_div", "max"), term.path, "supported arithmetic", op)
    x, y = (expr(a, env, reads=reads, differences=differences, local=local) for a in args)
    if op == "at":
        require((x, y) in reads, term.path, "proved index domain", (x, y))
        return f"({x} {y})"
    if op == "-":
        require((x, y) in differences, term.path, "proved nonnegative subtraction", (x, y))
    if op == "ceil_div":
        require(args[1].op == "literal" and args[1].value > 0, term.path, "positive constant divisor", y)
        return f"(({x} + {args[1].value - 1}) / {y})"
    if op == "max":
        return f"(max {x} {y})"
    return f"({x} {symbols[op]} {y})"
