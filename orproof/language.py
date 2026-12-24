"""Experimental .orp profile. Expand declarations into ordinary v1 before frozen lowering."""
from pathlib import Path

from core.math import Diagnostic, elaborate, require_kind
from core.math.terms import OPERATIONS
from core.wire import MODULE, limit
from frontends.program_text import _Parser

INTERVAL = Path(__file__).resolve().parents[1]/"library/p7/Interval.orp"


def substitute(tree, env):
    if isinstance(tree,list):
        return [tree[0],*(substitute(t,env) for t in tree[1:])]
    return env.get(tree,tree) if isinstance(tree,str) else tree


def render(term,variables):
    """Serialize typed primitives only. Source identifiers never enter Lean syntax."""
    if term.op=="global":
        return variables[term.value]
    if term.op=="literal":
        if type(term.value) is bool:
            return "True" if term.value else "False"
        if type(term.value) is int:
            return f"({term.value} : Int)"
    signs = {"+":"+","-":"-","*":"*","<":"<","<=":"≤","==":"=","and":"∧","or":"∨"}
    if term.op not in signs:
        raise Diagnostic("E_CAPABILITY",term.path,"integer arithmetic and logic",term.op)
    x,y = (render(t,variables) for t in term.args)
    return f"({x} {signs[term.op]} {y})"


class Profile(_Parser):
    def __init__(self,text):
        limit("/source","bytes",MODULE.size,len(text.encode("utf8")))
        super().__init__(text)
        self.symbols = {}
        self.declarations = []
        self.solves = {}

    def expand(self,node,line):
        if not isinstance(node,list):
            return node
        op,*args = node
        if op not in self.symbols:
            return [op,*(self.expand(t,line) for t in args)]
        params,body = self.symbols[op]
        if len(params)!=len(args):
            line.fail(f"{len(params)} arguments for {op}")
        value = substitute(body,dict(zip(params,(self.expand(t,line) for t in args))))
        MODULE.check(value,f"/line/{line.number}")
        return value

    def declaration(self,line):
        kind,name = line.take(),line.name()
        reserved = set(OPERATIONS)|{"at","sum","maximum","ceil_div","rat","fill","IntervalMin"}
        if name in reserved or any(d["name"]==name for d in self.declarations):
            line.fail("fresh mathematical name")
        params = line.args(line.name)
        if len(params)!=len(set(params)):
            line.fail("distinct integer parameters")
        path = f"/line/{line.number}"
        env = dict.fromkeys(params,"Int")
        variables = {p:f"x{i}" for i,p in enumerate(params)}
        guard = None
        if kind=="lemma" and line.accept("when"):
            guard = elaborate(self.expand(line.expr(),line),env,path)
            require_kind(guard,("Bool",))
        line.take("=")
        tree = self.expand(line.expr(),line)
        use = None
        if kind=="lemma" and line.accept("using"):
            ref = line.name()
            match = next(((i,d) for i,d in enumerate(self.declarations)
                          if d["kind"]=="lemma" and d["name"]==ref),None)
            if match is None:
                line.fail("previously declared lemma")
            i,prior = match
            actual = line.args(line.expr)
            if len(actual)!=len(prior["params"]):
                line.fail("lemma arity")
            arguments = []
            for term in actual:
                typed = elaborate(self.expand(term,line),env,path)
                require_kind(typed,("Nat","Int"))
                arguments.append(render(typed,variables))
            use = dict(index=i,arguments=arguments)
        line.end()
        typed = elaborate(tree,env,path)
        require_kind(typed,("Nat","Int") if kind=="define" else ("Bool",))
        rhs = render(typed,variables)
        if guard is not None:
            rhs = f"{render(guard,variables)} → {rhs}"
        if kind!="lemma":
            self.symbols[name] = params,tree
        self.declarations.append(dict(kind=kind,name=name,params=params,line=line.number,rhs=rhs,use=use))

    def read(self,indent):
        line = super().read(indent)
        original = line.expr
        line.expr = lambda minimum=1:self.expand(original(minimum),line)
        return line

    def stmt(self,line,path,main):
        if line.accept("solve"):
            dest = line.name()
            line.take("=")
            direction = line.take()
            args = line.args(line.expr)
            if direction not in ("minimize","maximize") or len(args)!=3:
                line.fail("minimize or maximize(lower, upper, coefficient)")
            if direction=="maximize":
                args[2] = ["-",0,args[2]]
            self.solves[path] = dict(line=line.number,direction=direction)
            return ["call",dest,"IntervalMin",args]
        if main and line.token=="recover":
            line.tokens[line.index] = "return"
        return super().stmt(line,path,main)

    def compile(self):
        # Remove only declarations following the mandatory version header.
        while len(self.lines)>1 and self.lines[1].token in ("define","predicate","lemma"):
            line = self.lines.pop(1)
            if line.indent:
                line.fail("top-level declaration")
            self.declaration(line)
        spec,spans = self.parse()
        if self.solves:
            library = _Parser(INTERVAL.read_text(encoding="utf8"))
            helper = library.procedure(f'/procedures/{len(spec["procedures"])}')
            if library.peek():
                library.peek().fail("one interval procedure")
            spec["procedures"].append(helper)
        MODULE.check(spec,"/source")
        return spec,spans
