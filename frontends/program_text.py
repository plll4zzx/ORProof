"""Indentation-sensitive ORProof v1 parser. No host evaluation or dynamic imports."""
import re

from core.math import Diagnostic
from core.program import SCHEMA
from core.wire import INTEGER_DIGITS, MODULE, limit

TOKEN = re.compile(r"[^\W\d]\w*|[0-9]+|==|<=|->|[()=+*,:?\[\]<\-]")
POWER = {"or": 1, "and": 2, "<": 3, "<=": 3, "==": 3, "+": 4, "-": 4, "*": 5}


class _Line:
    def __init__(self, text, number, prior):
        self.number = number
        self.indent = len(text) - len(text.lstrip(" "))
        self.tokens, self.columns = [], []
        self.index = 0
        pos = self.indent
        nesting = 0
        while pos < len(text):
            if text[pos] == " ":
                pos += 1
                continue
            token = TOKEN.match(text, pos)
            if not token:
                raise Diagnostic("E_SYNTAX", f"/line/{number}/{pos + 1}", "language token", text[pos])
            value = token.group()
            loc = f"/line/{number}/{pos + 1}"
            limit(loc, "tokens", MODULE.nodes, prior+len(self.tokens)+1)
            if value in ("(", "["):
                nesting += 1
                limit(loc, "depth", MODULE.depth, nesting)
            elif value in (")", "]"):
                nesting -= 1
            elif value.isdecimal():
                limit(loc, "number_characters", INTEGER_DIGITS, len(value))
            self.tokens.append(value)
            self.columns.append(pos + 1)
            pos = token.end()
        self.columns.append(len(text) + 1)

    @property
    def token(self):
        return self.tokens[self.index] if self.index < len(self.tokens) else ""

    def fail(self, expected):
        raise Diagnostic("E_SYNTAX", f"/line/{self.number}/{self.columns[self.index]}",
                         expected, self.token or "end of line")

    def take(self, token=None):
        value = self.token
        if not value or token is not None and value != token:
            self.fail(token or "token")
        self.index += 1
        return value

    def accept(self, token):
        if self.token != token:
            return False
        self.take()
        return True

    def name(self):
        if not self.token.isidentifier() or self.token in ("true", "false", "and", "or"):
            self.fail("identifier")
        return self.take()

    def end(self):
        if self.token:
            self.fail("end of line")

    def args(self, read):
        self.take("(")
        values = []
        if not self.accept(")"):
            while True:
                values.append(read())
                if not self.accept(","):
                    break
            self.take(")")
        return values

    def expr(self, minimum=1):
        if self.accept("("):
            value = self.expr()
            self.take(")")
        elif self.accept("-"):
            if not self.token.isdecimal():
                self.fail("integer")
            value = -int(self.take())
        elif self.token.isdecimal():
            value = int(self.take())
        elif self.token in ("true", "false"):
            value = self.take() == "true"
        else:
            value = self.name()
            if self.token == "(":
                args = self.args(self.expr)
                value = {"rat": args} if value == "rat" else [value, *args]
        while self.accept("["):
            value = ["at", value, self.expr()]
            self.take("]")
        compared = False
        while POWER.get(self.token, 0) >= minimum:
            power = POWER[self.token]
            if power == 3:
                if compared:
                    self.fail("one comparison or explicit logical connective")
                compared = True
            op = self.take()
            value = [op, value, self.expr(power + 1)]
        return value

    def assignment(self):
        lhs = self.name()
        if self.accept("["):
            lhs = ["at", lhs, self.expr()]
            self.take("]")
        self.take("=")
        return [lhs, self.expr()]


class _Parser:
    def __init__(self, text):
        self.lines = []
        self.spans = {}
        count = 0
        for n, line in enumerate(text.splitlines(), 1):
            line = line.partition("#")[0].rstrip()
            if line:
                item = _Line(line, n, count)
                count += len(item.tokens)
                self.lines.append(item)
        self.i = 0

    def peek(self):
        return self.lines[self.i] if self.i < len(self.lines) else None

    def read(self, indent):
        line = self.peek()
        if not line:
            raise Diagnostic("E_SYNTAX", "/eof", "another line", "end of file")
        if line.indent != indent:
            line.fail(f"{indent} spaces of indentation")
        self.i += 1
        return line

    def nested(self, parent):
        line = self.peek()
        if not line or line.indent <= parent.indent:
            parent.fail("indented block")
        return line.indent

    def body(self, indent, path, main):
        limit(path, "depth", MODULE.depth, path.count("/"))
        body = []
        while self.peek() and self.peek().indent >= indent:
            line = self.read(indent)
            loc = f"{path}/{len(body)}"
            self.spans[loc] = (line.number, line.indent + 1)
            body.append(self.stmt(line, loc, main))
            line.end()
        if not body:
            raise Diagnostic("E_SYNTAX", path, "nonempty body", [])
        return body

    def child(self, line, path, main):
        line.end()
        return self.body(self.nested(line), path, main)

    def otherwise(self, line, path, main, default):
        look = self.peek()
        if look and look.indent == line.indent and look.token == "else":
            alt = self.read(line.indent)
            alt.take()
            return self.child(alt, path, main)
        return default

    def stmt(self, line, path, main):
        op = line.take()
        if op in ("frontier", "visit", "prune", "exclude", "finish", "suspend", "phase"):
            return [op, line.name()]
        if op == "focus":
            name = line.name()
            line.take("at")
            return [op, name, line.expr()]
        if op == "split":
            name = line.name()
            line.take("on")
            axis = line.expr()
            values = line.args(line.expr) if line.accept("values") else None
            return [op, name, axis, values]
        if op == "commit":
            lhs, value = line.assignment()
            if type(lhs) is not list:
                line.fail("indexed decision")
            return [op, lhs[1], lhs[2], value]
        if op in ("let", "state", "call", "query", "memo"):
            name = line.name()
            line.take("=")
            if op in ("call", "query", "memo"):
                return [op, name, line.name(), line.args(line.expr)]
            return [op, name, line.expr()]
        if op == "update":
            pairs = [line.assignment()]
            while line.accept(","):
                pairs.append(line.assignment())
            return [op, pairs]
        if op == "if":
            test = line.expr()
            yes = self.child(line, path + "/2", main)
            return [op, test, yes, self.otherwise(line, path + "/3", main, [])]
        if op == "while":
            guard = line.expr()
            inv = []
            while line.accept("invariant"):
                inv.append(line.expr())
            line.take("decreases")
            rank = line.expr()
            return [op, guard, inv, rank, self.child(line, path + "/4", main)]
        if op == "choose":
            name = line.name()
            line.take("in")
            line.take("range")
            line.take("(")
            size = line.expr()
            line.take(")")
            line.take("where")
            guard = line.expr()
            score = 0
            if line.accept("prefer"):
                score = ["hole", line.name()] if line.accept("?") else line.expr()
            line.end()
            return [op, name, size, guard, score, self.otherwise(line, path + "/5", main, None)]
        if op == "return" and main:
            point = {}
            while True:
                name = line.name()
                if name in point:
                    line.fail("unique output")
                line.take("=")
                point[name] = line.expr()
                if not line.accept(","):
                    break
            return [op, point]
        if op in ("assert", "return"):
            return [op, line.expr()]
        if op == "?":
            return ["hole", line.name()]
        line.fail("program statement")

    def procedure(self, path):
        line = self.read(0)
        self.spans[path] = (line.number, 1)
        line.take("procedure")
        name = line.name()

        def param():
            key = line.name()
            line.take(":")
            return [key, line.name()]

        params = line.args(param)
        line.take("->")
        result = line.name()
        line.end()
        indent = self.nested(line)
        spec = dict(name=name, params=params, result=result, requires=[], ensures=[], decreases=None)
        while self.peek() and self.peek().token in ("requires", "ensures", "decreases"):
            attr = self.read(indent)
            key = attr.take()
            if key == "decreases":
                if spec[key] is not None:
                    attr.fail("one rank per procedure")
                spec[key] = attr.expr()
                loc = path + "/" + key
            else:
                loc = f"{path}/{key}/{len(spec[key])}"
                spec[key].append(attr.expr())
            self.spans[loc] = (attr.number, indent + 1)
            attr.end()
        spec["body"] = self.body(indent, path + "/body", False)
        return spec

    def parse(self):
        version = self.read(0)
        version.take("program")
        version.take("v1")
        version.end()
        procedures = []
        while self.peek() and self.peek().token == "procedure":
            procedures.append(self.procedure(f"/procedures/{len(procedures)}"))
        line = self.read(0)
        line.take("algorithm")
        name = line.name()
        line.take("(")
        line.take(")")
        line.take("implements")
        host = line.name()
        self.spans[""] = (line.number, 1)
        body = self.child(line, "/body", True)
        if self.peek():
            self.peek().fail("end of file")
        return dict(schema=SCHEMA, name=name, implements=host, procedures=procedures, body=body), self.spans


def parse(text):
    """Return the same structured source accepted by lower, plus diagnostic positions."""
    try:
        limit("/source", "bytes", MODULE.size, len(text.encode("utf8")))
        spec, spans = _Parser(text).parse()
        MODULE.check(spec, "/source")
        return spec, spans
    except RecursionError as exc:
        raise Diagnostic("E_DEPTH", "/source", "shallower syntax", "nesting limit") from exc
