"""Translate typed declarations and structured proofs. Only generated names reach Lean."""
from core.math import Diagnostic
from core.wire import MODULE, limit
from frontends.program_text import _Parser

FORMS = ("object","def","theorem","machine","observe","input","emit","solveFold","inductive")
TYPES = {"Int":0,"Nat":0,"Bool":0,"Prop":0,"List":1,"Option":1,"Prod":2,"Fn":2,"Set":1}
OPS = {"+":"+","-":"-","*":"*","==":"=","<":"<","<=":"≤","and":"∧","or":"∨","implies":"→"}
PRIMITIVES = {"length":("List.length",1),"cons":("List.cons",2),"some":("Option.some",1),
              "not":("Not",1),"succ":("Nat.succ",1),"concatList":("List.append",2)}


def call(fn,args):
    return "("+fn+" "+" ".join(args)+")" if args else fn


def fold_agreement(idx,row):
    """Compare the executable visitor with Lean's elimination rule for arbitrary handlers."""
    types = [f"T{i}" for i in range(len(row["types"]))]
    data = call(f"Data{idx}",types)
    handlers = [f"h{i}" for i in range(len(row["variants"]))]
    args = [f"{{{t} : Type}}" for t in [*types,"R"]]
    cases = []
    proof = ["by","  intro "+" ".join([*types,"R",*handlers,"root"]),"  induction root with"]
    for j,(_,fields) in enumerate(row["variants"]):
        h = handlers[j]
        signature = ["R" if field=="Self" else field for field in fields]
        args.append(f"({h} : "+" → ".join([*signature,"R"])+")")
        names = [f"v{k}" for k in range(len(fields))]
        children = [k for k,t in enumerate(fields) if t=="Self"]
        hypotheses = {k:f"ih{k}" for k in children}
        binders = [*names,*hypotheses.values()]
        values = [hypotheses.get(k,x) for k,x in enumerate(names)]
        cases.append("(fun "+" ".join(binders)+" => "+call(h,values)+")" if binders else h)
        proof.append("  | "+" ".join([f"alt{j}",*binders])+" =>")
        if children:
            expanded = [call(f"reduce{idx}",[*handlers,x]) if k in hypotheses else x
                        for k,x in enumerate(names)]
            proof.append("    change "+call(h,expanded)+" = _")
            proof.append("    rw ["+", ".join(hypotheses.values())+"]")
        else:
            proof.append("    rfl")
    args.append(f"(root : {data})")
    actual = call(f"reduce{idx}",[*handlers,"root"])
    spec = call(f"Data{idx}.rec (motive := fun _ => R)",[*cases,"root"])
    return "∀ "+" ".join(args)+", "+actual+" = "+spec,"\n".join(proof)


class Builder:
    def __init__(self,profile):
        self.profile = profile
        self.symbols = {}
        self.env,self.types,self.deps = {},{},set()
        self.steps = []
        for i,row in enumerate(profile.declarations):
            n = row["name"]
            if row.get("form")=="inductive":
                self.symbols[n] = (n,"object",f"Data{i}",len(row["types"]))
                for j,(tag,fields) in enumerate(row["variants"]):
                    self.symbols[tag] = (n,"term",f"Data{i}.alt{j}",len(fields))
            elif row["kind"]=="object":
                self.symbols[n] = (n,"object",f"Obj{i}",len(row["types"]))
                for j,field in enumerate(row["params"]):
                    self.symbols[field] = (n,"term",f"Obj{i}.f{j}",1)
                self.symbols[n+"()"] = (n,"term",f"Obj{i}.mk",len(row["params"]))
            else:
                kind = "lemma" if row["kind"]=="lemma" else "term"
                self.symbols[n] = (n,kind,kind+str(i),len(row["params"]))

    def fresh(self,line):
        return self.bindable(line,line.name())

    def bindable(self,line,name):
        if not isinstance(name,str) or not name.isidentifier():
            line.fail("identifier")
        if (name in ("foldNat","foldList","foldLeft","nil","member","implies","rat","btrue","bfalse","chooseWhen",
                     "Self","foldData","matchData","matchList","forEvery","lambdaOf")
                or name in self.symbols or name in self.types or name in self.env
                or name in TYPES or name in PRIMITIVES):
            line.fail("unambiguous fresh name")
        return name

    def lookup(self,name,kind,count):
        item = self.symbols.get(name)
        if not item or item[1]!=kind or item[3]!=count:
            raise Diagnostic("E_NAME",f"/line/{self.line.number}/1",f"{kind} with {count} arguments",name)
        self.deps.add(item[0])
        return item[2]

    def type_expr(self):
        line = self.line
        name = line.name()
        args = []
        if line.accept("["):
            args.append(self.type_expr())
            while line.accept(","):
                args.append(self.type_expr())
            line.take("]")
        return self.type_application(name,args)

    def type_application(self,name,args):
        if name in self.types and not args:
            return self.types[name]
        if name=="Fn" and len(args)==2:
            return f"({args[0]} → {args[1]})"
        if name=="Set" and len(args)==1:
            return f"({args[0]} → Prop)"
        if TYPES.get(name)==len(args):
            return call(name,args)
        return call(self.lookup(name,"object",len(args)),args)

    def binder_type(self,node):
        if isinstance(node,str):
            return self.type_application(node,[])
        if isinstance(node,list) and len(node)==3 and node[0]=="at" and isinstance(node[1],str):
            return self.type_application(node[1],[self.binder_type(node[2])])
        self.line.fail("named quantifier domain")

    def expr(self,node):
        if type(node) is int:
            return "("+str(node)+")"
        if type(node) is bool:
            return "True" if node else "False"
        if node in ("btrue","bfalse"):
            return node[1:]
        if isinstance(node,str) and node in self.env:
            return self.env[node]
        if isinstance(node,str) and node in self.symbols:
            owner,category,symbol,arity = self.symbols[node]
            if category=="term" and arity>0:
                self.deps.add(owner)
                return symbol
        if not isinstance(node,list):
            self.line.fail("declared variable or expression")
        op,*args = node
        if op in ("forEvery","lambdaOf"):
            if len(args)!=3:
                self.line.fail("domain, fresh binder, body")
            domain = self.binder_type(args[0])
            name = self.bindable(self.line,args[1])
            slot = "q"+str(len(self.env))
            self.env[name] = slot
            try:
                body = self.expr(args[2])
            finally:
                del self.env[name]
            if op=="lambdaOf":
                return f"(fun {slot} : {domain} => {body})"
            return f"(∀ {slot} : {domain}, ({body} : Prop))"
        values = [self.expr(a) for a in args]
        if not isinstance(op,str):
            self.line.fail("named expression")
        if op=="chooseWhen" and len(args)==3:
            condition,yes,no = values
            return f"(if {condition} then {yes} else {no})"
        if op=="nil" and not args:
            return "List.nil"
        if op=="member" and len(args)==2:
            return call(values[1],[values[0]])
        if op in self.env:
            return call(self.env[op],values)
        if op in OPS and len(args)==2:
            return f"({values[0]} {OPS[op]} {values[1]})"
        if op in PRIMITIVES and len(args)==PRIMITIVES[op][1]:
            return call(PRIMITIVES[op][0],values)
        if op+"()" in self.symbols:
            op += "()"
        return call(self.lookup(op,"term",len(args)),values)

    def reference(self,line):
        name = line.name()
        if name in self.env and line.token!="(":
            return self.env[name]
        args = line.args(line.expr)
        values = [self.expr(a) for a in args]
        lemma = self.lookup(name,"lemma",len(args))
        if line.accept("given"):
            proof = line.name()
            if proof not in self.env:
                line.fail("previous proof")
            values.append(self.env[proof])
        return call(lemma,values)

    def block(self,parser,parent,level=0):
        limit("/proof","depth",MODULE.depth,level)
        indent = parser.nested(parent)
        result = []
        while parser.peek() and parser.peek().indent>=indent:
            self.line = line = _Parser.read(parser,indent)
            op = line.take()
            slot = "h"+str(len(self.steps))
            if op!="branch":
                self.steps.append(dict(line=line.number,column=line.indent+1,operation=op))
            if op=="intro":
                name = self.fresh(line)
                self.env[name] = slot
                step = "intro "+slot
            elif op in ("omega","rfl","assumption","ac_rfl","decide","simp","constructor","split"):
                step = op
            elif op=="have":
                name = self.fresh(line)
                if line.accept(":"):
                    target = self.expr(line.expr())
                    line.take("by")
                    step = f"have {slot} : {target} := by"
                    line.end()
                    result.append(step)
                    result.extend(self.child(parser,line,level))
                    self.env[name] = slot
                    continue
                line.take("=")
                step = f"have {slot} := "+self.reference(line)
                self.env[name] = slot
            elif op in ("exact","apply","rewrite","backward"):
                ref = self.reference(line)
                step = (op+" "+ref if op in ("exact","apply") else
                        "rw ["+("← " if op=="backward" else "")+ref+"]")
            elif op=="change":
                step = "change "+self.expr(line.expr())
            elif op=="separate":
                name = line.name()
                if name not in self.env:
                    line.fail("local conjunction")
                line.take("as")
                left = self.fresh(line)
                self.env[left] = slot+"a"
                line.take(",")
                right = self.fresh(line)
                self.env[right] = slot+"b"
                step = (f"have {slot}a := And.left {self.env[name]}; "
                        f"have {slot}b := And.right {self.env[name]}")
            elif op=="specialize":
                name = line.name()
                if name not in self.env:
                    line.fail("local hypothesis")
                args = line.args(line.expr)
                if not args:
                    line.fail("specialization arguments")
                step = "specialize "+self.env[name]+" "+" ".join(self.expr(a) for a in args)
            elif op=="simplify":
                name = line.name()
                if name not in self.env:
                    line.fail("local hypothesis")
                step = "simp ["+self.env[name]+"]"
            elif op=="unfold":
                name = line.name()
                if name not in self.symbols or self.symbols[name][1]!="term":
                    line.fail("definition")
                step = "unfold "+self.lookup(name,"term",self.symbols[name][3])
            elif op=="cases":
                step = "by_cases "+slot+" : "+self.expr(line.expr())
            elif op=="branch":
                line.end()
                child = self.child(parser,line,level)
                result.extend(["· "+child[0].lstrip(),*child[1:]])
                continue
            elif op in ("induct","inductList","inductData","disjoin"):
                name = line.name()
                if name not in self.env:
                    line.fail("local disjunction" if op=="disjoin" else "induction parameter")
                variants = None
                if op=="inductData":
                    data_index,variants = self.datatype(line)
                extra = []
                if op!="disjoin" and line.accept("generalizing"):
                    while True:
                        var = line.name()
                        if var not in self.env or var==name or var in extra:
                            line.fail("distinct parameter to generalize")
                        extra.append(var)
                        if not line.accept(","):
                            break
                line.end()
                gen = " generalizing "+" ".join(self.env[v] for v in extra) if extra else ""
                using = f" using Data{data_index}.rec" if variants else ""
                tactic = "cases " if op=="disjoin" else "induction "
                result.append(tactic+self.env[name]+using+gen+" with")
                cases = (("nil",0),("cons",3)) if op=="inductList" else (("zero",0),("succ",2))
                if op=="disjoin":
                    cases = (("inl",1),("inr",1))
                elif variants:
                    cases = [(tag,len(fields)+fields.count("Self")) for tag,fields in variants]
                case_indent = parser.nested(line)
                for index,(tag,count) in enumerate(cases):
                    arm = _Parser.read(parser,case_indent)
                    arm.take(tag)
                    self.steps.append(dict(line=arm.number,column=arm.indent+1,operation=tag))
                    outer = self.env.copy()
                    bound = []
                    for j in range(count):
                        binder = self.fresh(arm)
                        self.env[binder] = slot+"b"+str(j)
                        bound.append(self.env[binder])
                    arm.end()
                    label = f"alt{index}" if variants else tag
                    result.append("| "+" ".join([label,*bound])+" =>")
                    result.extend(self.child(parser,arm,level))
                    self.env = outer
                continue
            else:
                line.fail("structured proof step")
            line.end()
            result.append(step)
        return result

    def child(self,parser,line,level):
        env = self.env.copy()
        block = self.block(parser,line,level+1)
        self.env = env
        return ["  "+s for s in block]

    def machine(self,parser,line,out,owner,prefix,idx,quantified):
        """Compile updates to endomorphisms and independently specify record updates."""
        obj = next((d for d in self.profile.declarations
                    if d["kind"]=="object" and d["name"]==owner),None)
        if obj is None:
            line.fail("object state type")
        line.end()
        indent = parser.nested(line)
        self.line = init = _Parser.read(parser,indent)
        init.take("state")
        state = self.fresh(init)
        init.take("=")
        initial = self.expr(init.expr())
        init.end()
        self.env[state] = "st"
        self.steps.append(dict(line=init.number,column=init.indent+1,operation="state"))
        constructor = self.symbols[owner+"()"][2]
        fields = obj["params"]
        actions = []
        specs = []
        size = 0
        reference = [f"let st : {out} := {initial}"]
        while parser.peek() and parser.peek().indent>=indent:
            self.line = update = _Parser.read(parser,indent)
            update.take("update")
            field = update.name()
            if field not in fields:
                update.fail("field of state object")
            update.take("=")
            expr = self.expr(update.expr())
            update.end()
            limit("/machine","nodes",MODULE.nodes,(len(actions)+1)*len(fields))
            values = [expr if k==field else call(self.symbols[k][2],["st"]) for k in fields]
            actions.append(f"(fun st : {out} => "+call(constructor,values)+")")
            size += len(actions[-1].encode())
            limit("/machine","bytes",MODULE.size,size)
            spec = "{ st with f"+str(fields.index(field))+" := "+expr+" }"
            reference.append("let st := "+spec)
            specs.append(f"(fun st : {out} => "+spec+")")
            self.steps.append(dict(line=update.number,column=update.indent+1,operation="update",field=field))
        if not actions:
            init.fail("at least one update")
        del self.env[state]
        argnames = [*self.types.values(),*self.env.values()]
        actual = call("@term"+str(idx),argnames)
        plan = call("@updates"+str(idx),argnames) if argnames else f"updates{idx}"
        bind = f"fun {prefix} => " if prefix else ""
        value = bind+f"({initial}, ["+", ".join(actions)+"])"
        run = f"(List.foldl (fun s f => f s) {plan}.1 {plan}.2)"
        goals = [quantified+f"{plan}.1 = {initial}"]
        goals.extend(quantified+f"{plan}.2[{j}]? = some {fn}" for j,fn in enumerate(specs))
        goals.append(quantified+f"{plan}.2.length = {len(actions)}")
        spec = "("+"; ".join([*reference,"st"])+")"
        return run,dict(signature=quantified+out,value=value,execute=bind+run,updates=goals,
                        plan_type=quantified+f"Prod {out} (List ({out} → {out}))",
                        correspondence=quantified+actual+" = "+spec)

    def datatype(self,line):
        name = line.name()
        for i,row in enumerate(self.profile.declarations):
            if row["name"]==name and row.get("form")=="inductive":
                self.deps.add(name)
                return i,row["variants"]
        line.fail("previously declared inductive type")

    def inductive(self,line,parser,name,idx):
        """Only direct Self positions may recurse. Lean also checks positivity."""
        line.end()
        indent = parser.nested(line)
        variants = []
        tags = {name}
        while parser.peek() and parser.peek().indent>=indent:
            self.line = arm = _Parser.read(parser,indent)
            tag = self.fresh(arm)
            if tag in tags:
                arm.fail("distinct constructor")
            tags.add(tag)
            fields = arm.args(lambda: "Self" if arm.accept("Self") else self.type_expr())
            arm.end()
            variants.append((tag,fields))
        if not any("Self" not in fields for _,fields in variants):
            line.fail("at least one nonrecursive constructor")
        types = list(self.types.values())
        owner = f"Data{idx}"
        data = call(owner,types)
        header = " ".join(f"({t} : Type)" for t in types)
        implicit = " ".join(f"{{{t} : Type}}" for t in types)
        definitions = [f"inductive {owner} {header} where"]
        handlers,arms = [],[]
        for j,(_,fields) in enumerate(variants):
            field_types = [data if t=="Self" else t for t in fields]
            results = ["R" if t=="Self" else t for t in fields]
            definitions.append(f"  | alt{j} : "+" → ".join([*field_types,data]))
            handlers.append(f"(h{j} : "+" → ".join([*results,"R"])+")")
            args = [f"a{k}" for k in range(len(fields))]
            values = [f"(visit {arg})" if t=="Self" else arg for t,arg in zip(fields,args)]
            arms.append(f"  | .alt{j} "+" ".join(args)+" => "+call(f"h{j}",values))
        definitions.extend([f"def reduce{idx} {implicit} {{R : Type}} "+" ".join(handlers)+
                            f" (root : {data}) : R :=",
                            f"  let rec visit (node : {data}) : R := match node with",
                            *["  "+arm for arm in arms],"  visit root"])
        value = ("fun "+" ".join(types)+" => " if types else "")+data
        return variants,data,dict(signature=" → ".join(["Type"]*(len(types)+1)),
                                  value=value,structure="\n".join(definitions)+"\n")

    def eliminate(self,line,parser,out):
        form = line.take()
        if form=="matchList":
            variants = [("nil",[]),("cons",["item","rest"])]
        else:
            idx,variants = self.datatype(line)
        arg = self.expr(line.expr())
        line.end()
        indent = parser.nested(line)
        handlers = []
        for j,(tag,fields) in enumerate(variants):
            self.line = arm = _Parser.read(parser,indent)
            arm.take(tag)
            outer = self.env.copy()
            def bind():
                key = self.fresh(arm)
                self.env[key] = "a"+str(len(self.env))
                return self.env[key]
            names = arm.args(bind)
            if len(names)!=len(fields):
                arm.fail("constructor arity")
            arm.take("=")
            body = self.expr(arm.expr())
            arm.end()
            self.env = outer
            if form=="foldData":
                handlers.append("(fun "+" ".join(names)+" => "+body+")" if names else body)
            else:
                label = "List."+tag if form=="matchList" else f"Data{idx}.alt{j}"
                handlers.append("| "+label+" "+" ".join(names)+" => "+body)
        if parser.peek() and parser.peek().indent>=indent:
            parser.peek().fail("one arm per constructor")
        if form=="foldData":
            return call(f"reduce{idx} (R := {out})",[*handlers,arg])
        return "(match "+arg+" with "+" ".join(handlers)+")"

    def declaration(self,line,parser):
        self.line = line
        form = line.take()
        name = self.fresh(line)
        if line.accept("["):
            while True:
                t = self.fresh(line)
                self.types[t] = "T"+str(len(self.types))
                if not line.accept(","):
                    break
            line.take("]")
        def param():
            key = self.fresh(line)
            line.take(":")
            kind = self.type_expr()
            self.env[key] = "x"+str(len(self.env))
            return kind
        kinds = [] if form=="inductive" else line.args(param)
        if name in self.env or name in self.types:
            line.fail("distinct declaration name")
        params = list(self.env)
        types = list(self.types.values())
        idx = len(self.profile.declarations)
        generic = " ".join("{"+t+" : Type}" for t in types)
        args = " ".join(f"(x{i} : {k})" for i,k in enumerate(kinds))
        prefix = " ".join(t for t in (generic,args) if t)
        quantified = f"∀ {prefix}, " if prefix else ""
        guard = None
        start = parser.i
        if form=="inductive":
            kind = "define"
            variants,rhs,generated = self.inductive(line,parser,name,idx)
        elif form=="object":
            if not params:
                line.fail("nonempty fields")
            kind = "object"
            fields = "".join(f"  f{i} : {k}\n" for i,k in enumerate(kinds))
            header = " ".join("("+t+" : Type)" for t in types)
            structure = f"structure Obj{idx} {header} where\n"+fields
            rhs = call(f"Obj{idx}",types)
            signature = " → ".join(["Type"]*(1+len(types)))
            value = ("fun "+" ".join(types)+" => " if types else "")+rhs
            generated = dict(signature=signature,value=value,structure=structure)
        elif form=="machine":
            kind = "define"
            line.take(":")
            owner = line.token
            out = self.type_expr()
            rhs,generated = self.machine(parser,line,out,owner,prefix,idx,quantified)
        elif form=="solveFold":
            from .objects import shape
            if params or types or not hasattr(self.profile,"external") or hasattr(self.profile,"fold"):
                line.fail("one closed solver fold in evaluate")
            kind = "define"
            line.take(":")
            out = self.type_expr()
            shape(self.profile.declarations,out)
            line.take("=")
            line.take("maximizeBelow")
            keys = line.args(line.name)
            if len(keys)!=5:
                line.fail("items, initial, upper bounds, transition, reference")
            xs,initial,bounds,step,ref = [self.lookup(k,"term",a)
                                         for k,a in zip(keys,(0,0,2,3,2))]
            source = self.profile.declarations[int(xs[4:])]
            seq = source["generated"]["signature"]
            if source["form"]!="input" or not seq.startswith("(List "):
                line.fail("input list")
            item = seq[6:-1]
            rhs = (f"(List.foldl (fun (s : {out}) (x : {item}) => {ref} s x) "
                   f"({initial} : {out}) {xs})")
            generated = dict(signature=out,value=rhs)
            self.profile.fold = dict(index=idx,items=keys[0],sequence=xs,item=item,initial=initial,
                                     bounds=bounds,step=step,ref=ref,state=out)
        elif form=="input":
            from .objects import literal, shape
            kind = "define"
            if params or types or not hasattr(self.profile,"external"):
                line.fail("closed input in evaluate")
            line.take(":")
            out = self.type_expr()
            if name not in self.profile.external:
                raise Diagnostic("E_MISSING","/data/"+name,out,"missing")
            rhs = literal(shape(self.profile.declarations,out),self.profile.external[name],"/data/"+name)
            generated = dict(signature=out,value=rhs)
        elif form in ("def","observe","emit"):
            kind = "define"
            line.take(":")
            out = self.type_expr()
            line.take("=")
            if form=="observe" and (params or types or out!="Int"):
                line.fail("closed Int observation")
            if form=="emit":
                from .objects import shape
                if params or types or not hasattr(self.profile,"external"):
                    line.fail("closed output in evaluate")
                shape(self.profile.declarations,out)
            if line.token in ("foldData","matchData","matchList"):
                rhs = self.eliminate(line,parser,out)
            elif line.token in ("foldList","foldLeft"):
                left = line.take()=="foldLeft"
                line.take("(")
                xs = self.expr(line.expr())
                line.take(",")
                base = self.expr(line.expr())
                for slot in ("item","acc"):
                    line.take(",")
                    self.env[self.fresh(line)] = slot
                line.take(",")
                body = self.expr(line.expr())
                line.take(")")
                folder = "List.foldl" if left else "List.foldr"
                step = f"(acc : {out}) item" if left else f"item (acc : {out})"
                rhs = f"({folder} (fun {step} => {body}) ({base} : {out}) {xs})"
            elif line.accept("foldNat"):
                line.take("(")
                count = self.expr(line.expr())
                line.take(",")
                base = self.expr(line.expr())
                line.take(",")
                i = self.fresh(line)
                self.env[i] = "idx"
                line.take(",")
                acc = self.fresh(line)
                self.env[acc] = "acc"
                line.take(",")
                body = self.expr(line.expr())
                line.take(")")
                rhs = f"(Nat.rec (motive := fun _ => {out}) {base} (fun idx acc => {body}) {count})"
            else:
                rhs = self.expr(line.expr())
            value = (f"fun {prefix} => " if prefix else "")+rhs
            generated = dict(signature=quantified+out,value=value)
        else:
            kind = "lemma"
            if line.accept("when"):
                guard = self.expr(line.expr())
            line.take("=")
            rhs = self.expr(line.expr())
            intro = types+list(self.env.values())
            if guard:
                rhs = guard+" → "+rhs
                intro.append("premise")
                if "premise" in self.env:
                    line.fail("reserved premise")
                self.env["premise"] = "premise"
            line.take("by")
            line.end()
            steps = (["intro "+" ".join(intro)] if intro else [])+self.block(parser,line)
            for i,step in enumerate(self.steps):
                step["offset"] = 1+int(bool(intro))+i
            generated = dict(statement=quantified+rhs,proof="by\n  "+"\n  ".join(steps))
        line.end()
        row = dict(form=form,name=name,params=params,kind=kind,line=line.number,types=list(self.types),
                   parameter_types=kinds,rhs=rhs,use=None,binders=[],premise=guard,
                   dependencies=sorted(self.deps),generated=generated,steps=self.steps,
                   script=[r.tokens for r in parser.lines[start:parser.i]])
        if form=="inductive":
            row["variants"] = variants
        MODULE.check(row,f"/line/{line.number}")
        self.profile.declarations.append(row)


def annotation(profile,line):
    line.take("prove")
    owner = line.name()
    loop = None
    if line.accept("loop"):
        if not line.token.isdecimal() or int(line.token)<1:
            line.fail("positive loop ordinal")
        loop = int(line.take())
    line.take("using")
    builder = Builder(profile)
    builder.line = line
    name = line.name()
    args = line.args(line.expr)
    lemma = builder.lookup(name,"lemma",len(args))
    line.end()
    profile.hints.append(dict(owner=owner,loop=loop,name=name,lemma=lemma,args=args,line=line.number))


def attach(comp,profile):
    from .diagnosis import bindings
    layout = bindings(comp)["procedures"]
    text,names,body,goals = profile.math_source
    comp.chunks[0] += text
    comp.names.extend(names)
    comp.checks.body.extend(body)
    comp.checks.goals.extend(goals)
    for i,(hint,line) in enumerate(zip(profile.hints,profile.hint_lines,strict=True)):
        owner = hint["owner"]
        candidates = [c for c in comp.sites if
                      (c.proc.name==owner if owner!="entry" else c.proc is comp.procs[0])
                      and (c.pc>=0)==bool(hint["loop"])]
        candidates.sort(key=lambda c:tuple(int(v) for v in comp.path(c).split("/") if v.isdecimal()))
        index = (hint["loop"] or 1)-1
        if index>=len(candidates):
            raise Diagnostic("E_NAME",f'/line/{hint["line"]}/1',"procedure or loop",owner)
        site = candidates[index]
        builder = Builder(profile)
        builder.line = line
        builder.env = {n:v.text for n,v in comp.gen.inputs.items()}
        proc = comp.procs.index(site.proc)
        slots = layout[proc]["slots"]
        for slot,name in slots.items():
            if site.pc>=0 or int(slot[1:])<len(site.proc.params):
                builder.env[name] = "s."+slot
        args = [builder.expr(a) for a in hint["args"]]
        decl = next(d for d in profile.declarations if d["name"]==hint["name"])
        if decl["premise"]:
            args.append("(by simp only [before] at h; omega)")
        fact = f'  have fact{i} := '+call(hint["lemma"],args)+"\n"
        comp.facts.setdefault(site.index,[]).append(fact)
        comp.proof_refs.setdefault(site.index,set()).update({hint["name"],*builder.deps})
