"""Typed .orp mathematical declarations. Expand declarations into ordinary v1 before frozen lowering."""
from pathlib import Path

from core.math import Diagnostic, elaborate, require_kind
from core.math.terms import OPERATIONS
from core.wire import MODULE, limit
from frontends.program_text import _Parser
from . import construction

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
    forms = ("define","predicate","lemma","set","function","relation")+construction.FORMS

    def __init__(self,text):
        self.modules = {}
        self.hints,self.hint_lines = [],[]
        self.uses = {}
        self.size = len(text.encode("utf8"))
        limit("/source","bytes",MODULE.size,self.size)
        super().__init__(text)
        self.symbols = {}
        self.declarations = []
        self.solves = {}
        self.sets = set()
        self.functions = set()
        self.dependencies = None
        self.scope = None

    def expand(self,node,line):
        if not isinstance(node,list):
            return node
        op,*args = node
        if op=="at" and isinstance(args[0],str) and args[0] in self.functions:
            op,args = args[0],args[1:]
        if op not in self.symbols:
            return [op,*(self.expand(t,line) for t in args)]
        params,body = self.symbols[op]
        if len(params)!=len(args):
            line.fail(f"{len(params)} arguments for {op}")
        actual = [self.expand(t,line) for t in args]
        if self.dependencies is not None:
            self.dependencies.add(op)
            for arg in actual:
                require_kind(elaborate(arg,self.scope,f"/line/{line.number}"),("Int","Nat"))
        else:
            self.uses.setdefault(line.number,set()).add(op)
        value = substitute(body,dict(zip(params,actual)))
        MODULE.check(value,f"/line/{line.number}")
        return value

    def declaration(self,line):
        form,name = line.take(),line.name()
        kind = {"function":"define","set":"predicate","relation":"predicate"}.get(form,form)
        reserved = set(OPERATIONS)|{"at","sum","maximum","ceil_div","rat","fill","IntervalMin","forall","exists","witness","in"}
        if name in reserved or any(d["name"]==name for d in self.declarations):
            line.fail("fresh mathematical name")
        params = line.args(line.name)
        if len(params)!=len(set(params)) or any(k in self.symbols or k==name for k in params):
            line.fail("distinct integer parameters without name capture")
        if form=="set" and not params:
            line.fail("set element followed by optional integer parameters")
        path = f"/line/{line.number}"
        env = dict.fromkeys(params,"Int")
        variables = {p:f"x{i}" for i,p in enumerate(params)}
        self.dependencies = set()
        self.scope = env
        guard = None
        if kind=="lemma" and line.accept("when"):
            guard = elaborate(self.expand(line.expr(),line),env,path)
            require_kind(guard,("Bool",))
        line.take("=")
        binders = []
        while kind=="lemma" and line.token in ("forall","exists"):
            quant,index = line.take(),line.name()
            if index in env or index in self.symbols or index==name:
                line.fail("fresh bound index")
            line.take("in")
            domain = line.name()
            if domain not in self.sets:
                line.fail("previously declared integer set")
            args = line.args(line.expr)
            for arg in args:
                require_kind(elaborate(arg,env,path),("Int","Nat"))
            witness = None
            if quant=="exists":
                line.take("witness")
                term = elaborate(line.expr(),env,path)
                require_kind(term,("Int","Nat"))
                witness = render(term,variables)
            line.take(",")
            env[index] = "Int"
            var = variables[index] = f"j{len(binders)}"
            test = self.expand([domain,index,*args],line)
            binders.append(dict(kind=quant,index=index,var=var,domain=domain,
                                test=render(elaborate(test,env,path),variables),witness=witness))
        tree = self.expand(line.expr(),line)
        use = None
        if kind=="lemma" and line.accept("using"):
            ref = line.name()
            self.dependencies.add(ref)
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
        for b in reversed(binders):
            symbol,link = ("∀","→") if b["kind"]=="forall" else ("∃","∧")
            rhs = f'{symbol} {b["var"]} : Int, ({b["test"]}) {link} ({rhs})'
        premise = render(guard,variables) if guard is not None else None
        if premise:
            rhs = f"{premise} → {rhs}"
        if form=="set":
            self.sets.add(name)
        if form=="function":
            self.functions.add(name)
        if kind!="lemma":
            self.symbols[name] = params,tree
        self.declarations.append(dict(kind=kind,name=name,params=params,line=line.number,rhs=rhs,use=use,
                                      form=form,dependencies=sorted(self.dependencies),binders=binders,
                                      premise=premise))
        self.dependencies = self.scope = None

    def read(self,indent):
        line = super().read(indent)
        original = line.expr
        line.expr = lambda minimum=1:self.expand(original(minimum),line)
        return line

    def stmt(self,line,path,main):
        if (line.token in ("let","state","call","query","memo","solve") and
                len(line.tokens)>1 and line.tokens[1] in self.functions):
            line.fail("local name distinct from indexed functions")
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
        while len(self.lines)>1 and self.lines[1].token in self.forms:
            line = self.lines.pop(1)
            if line.indent:
                line.fail("top-level declaration")
            self.declaration(line)
        spec,spans = self.parse()
        for proc in spec["procedures"]:
            if proc["name"] in self.symbols or any(n in self.functions for n,_ in proc["params"]):
                raise Diagnostic("E_NAME","/procedures","distinct program and math names",proc["name"])
        if self.solves:
            library = _Parser(INTERVAL.read_text(encoding="utf8"))
            helper = library.procedure(f'/procedures/{len(spec["procedures"])}')
            if library.peek():
                library.peek().fail("one interval procedure")
            spec["procedures"].append(helper)
        MODULE.check(spec,"/source")
        return spec,spans
