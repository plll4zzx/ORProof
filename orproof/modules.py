"""Resolve declaration-only siblings. The entry path is supplied by the caller."""
from hashlib import sha256
from pathlib import Path

from core.math import Diagnostic, identity
from frontends.program_text import _Parser
from . import construction
from core.wire import MODULE, limit


def location(declaration):
    source = dict(line=declaration["line"],column=1)
    if "file" in declaration:
        source.update(file=declaration["file"],chain=declaration["chain"])
    return source


def declaration_keys(rows):
    result = {}
    for row in rows:
        body = {k:v for k,v in row.items() if k not in ("line","steps")}
        if row["use"]:
            use = row["use"]
            index = use["index"]
            if type(index)!=int or not 0<=index<len(result):
                raise ValueError("invalid lemma reference")
            body["use"] = dict(name=rows[index]["name"],arguments=use["arguments"])
        deps = [result[k] for k in row["dependencies"]]
        result[row["name"]] = identity("math.declaration.v2",[body,deps])
    return result


def bindings(unit):
    """Bind program paths to the transitive identities of unexpanded symbols."""
    ids = declaration_keys(unit["declarations"])
    return {path:{n:ids[n] for n in names}
            for module in unit.get("modules",{}).values()
            for path,names in module.get("uses",{}).items()}


def compatible(old,unit,changes):
    if not old:
        return False
    def scope(ir):
        return {file:[edge["file"] for edge in data["imports"]]
                for file,data in ir.get("modules",{}).items()}
    if scope(old)!=scope(unit):
        return False
    # Earlier IRs lack program provenance. Retain the conservative cold path
    # for file-only revisions without a corresponding declaration delta.
    if old.get("modules")!=unit.get("modules"):
        if not any("uses" in m for m in old.get("modules",{}).values()):
            return False
        if old["source"]==unit["source"] and all(d["change"]=="unchanged" for d in changes):
            return False
    return True


def resolve(profile, entry, *, declarations_only=False):
    """Import each file once in postorder, retaining the exact UTF-8 input for replay."""
    if not profile.lines:
        return
    standalone = declarations_only and profile.lines[0].token=="math"
    if not standalone and not any(line.token in ("import","prove",*construction.FORMS) for line in profile.lines):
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
            typed = parser.peek().token in construction.FORMS
            line = _Parser.read(parser,0) if typed else parser.read(0)
            symbol = line.tokens[1] if len(line.tokens)>1 else None
            if symbol in definitions:
                raise Diagnostic("E_NAME",f"/line/{line.number}/1","unique declaration",
                                 dict(name=symbol,previous=definitions[symbol]))
            if not typed and any((d["kind"]=="object" and symbol in d["params"]) or
                                 any(tag==symbol for tag,_ in d.get("variants",[]))
                                 for d in profile.declarations):
                line.fail("name distinct from object fields")
            if typed:
                construction.Builder(profile).declaration(line,parser)
            else:
                profile.declaration(line)
            d = profile.declarations[-1]
            hidden = set(d["dependencies"])-visible
            if hidden:
                raise Diagnostic("E_IMPORT",f"/line/{line.number}/1","explicit dependency",sorted(hidden))
            d.update(file=name,chain=chain,tokens=list(line.tokens),imports=[e["file"] for e in edges])
            definitions[symbol] = location(d)
            visible.add(symbol)
        exports[name] = visible
        if text is not None or standalone:
            if parser.peek():
                parser.peek().fail("mathematical declarations only")
        else:
            while parser.peek() and parser.peek().token=="prove":
                line = _Parser.read(parser,0)
                construction.annotation(profile,line)
                profile.hint_lines.append(line)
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
