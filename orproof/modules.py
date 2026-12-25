"""Resolve declaration-only siblings. The entry path is supplied by the caller."""
from hashlib import sha256
from pathlib import Path

from core.math import Diagnostic
from core.wire import MODULE, limit


def location(declaration):
    source = dict(line=declaration["line"],column=1)
    if "file" in declaration:
        source.update(file=declaration["file"],chain=declaration["chain"])
    return source


def resolve(profile, entry, *, declarations_only=False):
    """Import each file once in postorder, retaining the exact UTF-8 input for replay."""
    if not profile.lines:
        return
    standalone = declarations_only and profile.lines[0].token=="math"
    if not standalone and not any(line.token=="import" for line in profile.lines):
        return
    path = Path(entry) if entry else None
    root = path.name if path else "<program>"
    exports = {}
    definitions = {}
    sources = profile.modules = {}
    total = profile.size
    tokens = sum(len(line.tokens) for line in profile.lines)

    def visit(parser, chain, text):
        nonlocal total,tokens
        name = chain[-1]
        header = parser.read(0)
        header.take("math" if text is not None or standalone else "program")
        header.take("v1")
        header.end()
        visible,edges = set(),[]
        while parser.peek() and parser.peek().token=="import":
            line = parser.read(0)
            line.take("import")
            line.take("math")
            child = line.name()+".orp"
            line.end()
            loc = f"/line/{line.number}/1"
            edges.append(dict(file=child,line=line.number))
            if child in chain:
                raise Diagnostic("E_IMPORT",loc,"acyclic imports",[*chain,child])
            if child not in exports:
                if not path:
                    raise Diagnostic("E_IMPORT",loc,"program path for sibling import",child)
                target = path.with_name(child)
                limit(loc,"depth",MODULE.depth,len(chain)+1)
                try:
                    if target.is_symlink() or not target.is_file():
                        raise ValueError("expected regular file")
                    with target.open("rb") as stream:
                        raw = stream.read(MODULE.size-total+1)
                    total += len(raw)
                    limit(loc,"bytes",MODULE.size,total)
                    source = raw.decode("utf8")
                except Diagnostic:
                    raise
                except (OSError,ValueError) as error:
                    raise Diagnostic("E_IMPORT",loc,"readable UTF-8 math module",child) from error
                try:
                    sub = type(profile)(source)
                    tokens += sum(len(row.tokens) for row in sub.lines)
                    limit("/line/1","tokens",MODULE.nodes,tokens)
                    visit(sub,[*chain,child],source)
                except Diagnostic as error:
                    if not hasattr(error,"chain"):
                        error.chain = [*chain,child]
                    raise
            visible.update(exports[child])
        item = dict(imports=edges)
        if text is not None:
            item.update(source=text,digest=sha256(text.encode("utf8")).hexdigest())
        sources[name] = item
        while parser.peek() and parser.peek().token in profile.forms:
            line = parser.read(0)
            symbol = line.tokens[1] if len(line.tokens)>1 else None
            if symbol in definitions:
                raise Diagnostic("E_NAME",f"/line/{line.number}/1","unique declaration",
                                 dict(name=symbol,previous=definitions[symbol]))
            profile.declaration(line)
            d = profile.declarations[-1]
            hidden = set(d["dependencies"])-visible
            if hidden:
                raise Diagnostic("E_IMPORT",f"/line/{line.number}/1","explicit dependency",sorted(hidden))
            d.update(file=name,chain=chain)
            definitions[symbol] = location(d)
            visible.add(symbol)
        exports[name] = visible
        if text is not None or standalone:
            if parser.peek():
                parser.peek().fail("mathematical declarations only")
        else:
            # Restore the version line for the ordinary program parser.
            parser.lines = [header,*parser.lines[parser.i:]]
            header.index = parser.i = 0

    try:
        visit(profile,[root],None)
    except Diagnostic as error:
        if not hasattr(error,"chain"):
            error.chain = [root]
        raise
    return standalone
