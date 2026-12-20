"""Resource limits at untrusted input boundaries. Internal math objects have no wire format limit."""
from dataclasses import dataclass
from json import JSONEncoder
from json.decoder import scanstring
from pathlib import Path
import re

from core.math import Diagnostic, loads


INTEGER_DIGITS = 4096
TOKEN = re.compile(r'[\[\]{}"]|[^ \t\n\r,:\[\]{}"]+')
SPACE = re.compile(r'[ \t\n\r]*')


def limit(path, unit, maximum, actual):
    if actual > maximum:
        raise Diagnostic("E_BUDGET", path, {unit: maximum}, {unit: actual})


@dataclass(frozen=True)
class Bounds:
    size: int
    depth: int
    nodes: int

    def read(self, path, loc):
        with Path(path).open("rb") as stream:
            raw = stream.read(self.size+1)
        return self.text(raw, loc)

    def text(self, raw, loc):
        limit(loc, "bytes", self.size, len(raw))
        try:
            return raw.decode("utf8")
        except UnicodeDecodeError as exc:
            raise Diagnostic("E_ENCODING", loc, "UTF-8", exc.start) from exc

    def load(self, path, loc):
        return self.parse(self.read(path, loc), loc)

    def encode(self, obj, loc, *, newline=False):
        """Bound the compact wire form before publishing it or using embedded edits."""
        self.check(obj, loc)
        encoder = JSONEncoder(ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)
        payload = bytearray()
        for part in encoder.iterencode(obj):
            payload.extend(part.encode("utf8"))
            limit(loc, "bytes", self.size, len(payload)+int(newline))
        if newline:
            payload.append(10)
        self.parse(payload.decode("utf8"), loc)
        return payload

    def parse(self, text, loc):
        """Bound the JSON tree before recursive decoding. Only loads determines validity."""
        limit(loc, "bytes", self.size, len(text.encode("utf8")))
        pos = depth = count = 0
        while True:
            match = TOKEN.search(text, pos)
            if not match:
                break
            pos = match.end()
            token = match.group()
            if token in ("]", "}"):
                depth -= 1
                if depth < 0:
                    raise Diagnostic("E_JSON", loc, "open container", "unexpected close")
                continue
            if token == '"':
                try:
                    value, pos = scanstring(text, pos)
                    value.encode("utf8")
                except ValueError as exc:
                    raise Diagnostic("E_JSON", loc, "Unicode JSON string", match.start()) from exc
                pos = SPACE.match(text, pos).end()
                if text.startswith(":", pos):
                    continue  # object keys are not value nodes
            elif token[0] in "-0123456789":
                limit(loc, "number_characters", INTEGER_DIGITS, len(token)-int(token[0] == "-"))
            count += 1
            limit(loc, "nodes", self.nodes, count)
            limit(loc, "depth", self.depth, depth+1)
            if token in ("[", "{"):
                depth += 1
        try:
            return loads(text)
        except Diagnostic as exc:
            raise Diagnostic(exc.code, loc.rstrip("/")+exc.path or "/", exc.expected, exc.actual) from exc

    def check(self, obj, loc):
        """Apply the same structural budget to in-memory inputs and lowered text syntax."""
        pending = [(iter((obj,)), 1)]
        count = 0
        while pending:
            children, depth = pending[-1]
            try:
                value = next(children)
            except StopIteration:
                pending.pop()
                continue
            count += 1
            limit(loc, "nodes", self.nodes, count)
            limit(loc, "depth", self.depth, depth)
            if isinstance(value, (dict, list, tuple)):
                entries = value.values() if isinstance(value, dict) else value
                pending.append((iter(entries), depth+1))


FRAME = Bounds(65_536, 64, 8192)
MODULE = Bounds(1_048_576, 64, 65_536)
REPORT = Bounds(16_777_216, 128, 1_048_576)
