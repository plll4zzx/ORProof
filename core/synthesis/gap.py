"""Derive alternative program and certificate edits from an instance ratio goal."""
import json
from fractions import Fraction

from core.analysis import declare_analysis
from core.analysis.spec import PHASES
from core.contracts import declare_contract
from core.math import Diagnostic, canonical, fields, identity
from core.program import run
from core.semantics import lower, points, read, reify, require, source_value
from .patches import PATCH, Slot, Space
from .research import Pending, Proposal, Research


def residual(upper, lower_bound, factor):
    """All numbers are in original units. Neither one-sided target is a pruning rule."""
    if upper is None or lower_bound is None:
        return dict(missing=[k for k,v in (("feasible_point",upper),("global_lower",lower_bound))
                             if v is None])
    if (type(upper) is not int or type(lower_bound) is not int or
            not 0 <= lower_bound <= upper or not isinstance(factor, Fraction) or factor < 1):
        raise Diagnostic("E_PREMISE","/gap","0 <= global lower <= feasible cost, ratio >= 1",
                         [lower_bound,upper,str(factor)])
    n,d = factor.numerator, factor.denominator
    return dict(upper=upper, lower=lower_bound, gap=canonical(max(Fraction(),upper-factor*lower_bound)),
                sufficient=d*upper <= n*lower_bound, fixed_lower_max_cost=n*lower_bound//d,
                fixed_upper_min_bound=(d*upper+n-1)//n)


def _authorize(ok, path, message, value):
    if not ok:
        raise Diagnostic("E_AUTHORITY",path,message,value)


def _encoded(model):
    return json.dumps(model,ensure_ascii=True,separators=(",",":")).encode("ascii")


def _subst(expr, name, replacement):
    if type(expr) is list:
        if not expr:
            raise Diagnostic("E_ENCODING","/constructor","nonempty term",expr)
        return [expr[0], *(_subst(a,name,replacement) for a in expr[1:])]
    return replacement if expr==name else expr


def _affine(coefs, values, constant=0):
    term = constant
    for a,x in zip(coefs,values):
        if a:
            term = ["+",term,["*",a,x]]
    return term


def _scan(model, constructor, target):
    """Pull back host feasibility and the desired cost through the fixed return."""
    cursor = "cursor"
    values = [_subst(constructor["return"][v["name"]],"picked",cursor) for v in model["variables"]]
    test = _subst(constructor["guard"],"index",cursor)
    for v,x in zip(model["variables"],values):
        test = ["and",test,["and",["<=",v["lo"],x],["<=",x,v["hi"]]]]
    if sum(len(g["rows"]) for g in model["scenarios"]) > 128:
        raise Diagnostic("E_ENCODING","/model/scenarios","up to 128 projected rows","scan expansion")
    for group in model["scenarios"]:
        for row in group["rows"]:
            lhs,rhs = _affine(row["coefficients"],values),row["rhs"]
            check = ["<=",lhs,rhs] if row["sense"]=="le" else ["<=",rhs,lhs]
            test = ["and",test,check]
    cost = _affine(model["objective"],values,model["constant"])
    test = ["and",test,["<=",cost,target]]
    width = constructor["extent"]
    return [["state","picked","index"],["state",cursor,0],
            ["while",["<",cursor,width],[["<=",cursor,width]],["-",width,cursor],
             [["if",test,[["update",[["picked",cursor]]]],[]],
              ["update",[[cursor,["+",cursor,1]]]]]]]


def _patch_terms(body):
    # This editable slot only exposes bounded scalar work. Reject aggregate
    # constructors and expanding products before handing a draft to the binder.
    def visit(x, depth=0):
        if type(x) is list:
            if depth > 160 or (x and type(x[0]) is str and x[0] in ("fill","sum","maximum","at")):
                raise Diagnostic("E_ENCODING","/body","scalar syntax of depth <= 160",depth)
            if x and x[0]=="*" and not any(type(a) is int for a in x[1:]):
                raise Diagnostic("E_ENCODING","/body","constant multiplier","product")
            for a in x:
                visit(a,depth+1)
    visit(body)
    if type(body) is not list or len(json.dumps(body)) > 65536:
        raise Diagnostic("E_ENCODING","/body","statement array <= 64 KiB","invalid patch size")


class Study:
    """Only the host can supply the original model, goal, code boundary and budgets."""
    def __init__(self, spec):
        fields(spec,"",("schema","model","ratio","seed","constructor","allow","fuel"))
        require(spec["schema"]=="orproof.gap.v1","/schema","orproof.gap.v1",spec["schema"])
        raw = _encoded(spec["model"])
        self.model, self.ir = read(raw),lower(raw)
        require(self.model==reify(self.ir),"/model","source reconstructed from IR","mismatch")
        _authorize(self.model["direction"]=="minimize" and self.model["guarantee"]=="feasible",
                   "/model","minimization model with feasibility, plus host ratio",self.model["guarantee"])
        self.groups = [s["name"] for s in self.model["scenarios"]]
        self.seed = spec["seed"]
        self.allow = spec["allow"]
        for key,items,allowed in (("seed",self.seed,self.groups),
                                  ("allow",self.allow,["change_program","provide_proof"])):
            _authorize(type(items) is list and all(s in allowed for s in items) and len(items)==len(set(items)),
                       "/"+key,allowed,items)
        self.fuel = spec["fuel"]
        require(type(self.fuel) is int and 0 < self.fuel <= 100000,"/fuel","1..100000",self.fuel)
        contract = declare_contract(self.ir.instance.problem,dict(
            schema="orproof.contract.v1",scope="instance",actions="fixed",stop="solution",steps=None,
            guarantees=[dict(kind="ratio",amount=spec["ratio"],reference="optimum")]),(self.ir.instance,))
        self.factor = contract.guarantees[0].amount
        units = ["steps","reads","writes","comparisons"]
        self.task = declare_analysis(contract,dict(
            schema="orproof.analysis.v1",target=0,trust="lean",
            algorithm_class=dict(schema="orproof.algorithm-class.v1",membership="total",revision="1"),
            computation=dict(schema="orproof.computation.v1",observations={},oracles={},cost_units=units,
                             charged_phases=list(PHASES),limits=dict.fromkeys(units),encoding="binary")))
        self.ctor = spec["constructor"]
        c = self.ctor
        fields(c,"/constructor",("extent","guard","score","return"))
        fields(c["return"],"/constructor/return",self.ir.order)
        _patch_terms([c["guard"], c["score"], *c["return"].values()])
        require(type(c["extent"]) is int and 0 < c["extent"] <= 4096,"/constructor/extent","1..4096",c["extent"])
        slot = Slot("improve","statements",[["let","picked","index"]],("index",),
                    ("state","let","if","while","update","assert"),64,"picked",("Nat",))
        template = dict(schema="orproof.program.v1",name="Construct",implements="host",procedures=[],
                        body=[["state","index",0],["choose","index",c["extent"],c["guard"],c["score"],None],
                              slot,["assert",["and",["<","picked",c["extent"]],
                                              _subst(c["guard"],"index","picked")]],
                              ["return",c["return"]]])
        self.space = Space(self.task,template)
        self.host = dict(task=self.task.id,ir=self.ir.id,contract=contract.id,model=identity("model",self.model),
                         unit=self.ir.unit,ratio=canonical(self.factor),reference="optimum",scope="instance",
                         space=self.space.id,base=self.space.seed.id,seed=self.seed,allow=self.allow,fuel=self.fuel)
        self.parent = identity("gap.parent.v1",self.host)
        self.seed_closed = False
        self.work = dict(executions=0,attempted_patches=0,steps=0,box_points=0,row_checks=0,comparisons=0)

    def actions(self):
        groups = [s for s in self.groups if s not in self.seed] if "provide_proof" in self.allow else []
        programs = "change_program" in self.allow
        candidates = []
        if programs and self.seed:
            candidates.append(dict(kind="change_program"))
        candidates.extend(dict(kind="provide_proof",add=s) for s in groups)
        if programs:
            candidates.extend(dict(kind="joint",add=s) for s in groups)
        return [dict(parent=self.parent,**edit) for edit in candidates]

    def authorize(self, action):
        if type(action) is not dict:
            raise Diagnostic("E_TYPE","/actions","object",action)
        kind = action.get("kind")
        separate = kind=="provide_proof"
        keys = ["parent","kind"]
        if kind in ("joint","provide_proof"):
            keys.append("add")
        if not separate and "body" in action:
            keys.append("body")
        fields(action,"/actions",keys)
        if action["parent"]!=self.parent:
            raise Diagnostic("E_STALE","/actions/parent",self.parent,action["parent"])
        _authorize({k:v for k,v in action.items() if k!="body"} in self.actions(),
                   "/actions","authorized edit on frozen host",action)

    def bound(self, edit, deps, *, reformulate=False, phase=None):
        if self.seed_closed:
            return Pending(dict(reason="baseline_sufficient"))
        active = edit["active"]
        if not active:
            return Pending(dict(missing="global_lower"))
        relaxed = dict(self.model,scenarios=[s for s in self.model["scenarios"] if s["name"] in active])
        rows = sum(len(s["rows"]) for s in relaxed["scenarios"])
        if reformulate:
            from .reformulation import solve
            mapped,best,examined = solve(relaxed,self.work["reformulation"],phase)
            # The target is rebuilt in Lean from exactly this ordering of rows.
            active = [s["name"] for s in relaxed["scenarios"]]
        else:
            best = None
            examined = 0
            for x in points(relaxed):
                failed,cost = source_value(relaxed,x)
                examined += 1
                if not failed and (best is None or cost < best["value"]):
                    best = dict(point=list(x),value=cost)
        self.work["box_points"] += examined
        self.work["row_checks"] += examined*rows
        evidence = dict(active=active,examined=examined,unit=self.ir.unit,witness=best)
        if reformulate:
            evidence["reformulation"] = mapped
        if best is None or best["value"]<0:
            return Pending(dict(**evidence,missing="nonnegative_global_lower"))
        return dict(**evidence,value=best["value"],scope="global")

    def compile_patch(self, body):
        _patch_terms(body)
        base = self.space.seed
        patch = dict(schema=PATCH,task=self.task.id,base=base.id,
                     edits=[dict(op="fill",node="improve",body=body)])
        return self.space.apply(base,patch,writable=("improve",))

    def program(self, edit, deps):
        if self.seed_closed:
            return Pending(dict(reason="baseline_sufficient"))
        base = self.space.seed
        revision = base
        target = None
        if edit:
            self.work["attempted_patches"] += 1
            bound = deps[edit["from_bound"]]["value"]
            target = int(self.factor*bound)
            body = edit["body"] if "body" in edit else _scan(self.model,self.ctor,target)
            revision = self.compile_patch(body)
        # Don't supply the original optimum as an oracle for candidate generation.
        # The interpreter checks feasibility, leaving nontrivial comparisons open.
        result = run(revision.program,self.task,self.ir.instance,fuel=self.fuel,limit=1)
        self.work["executions"] += 1
        self.work["steps"] += result["counts"].get("steps",0)
        evidence = dict(revision=revision.record(),target=target,execution=result)
        if result.get("exit",{}).get("conclusion") not in ("feasible","optimal"):
            return Pending(dict(**evidence,missing="verified_feasible_point"))
        named = result["output"]["point"]
        point = [named[k] for k in self.ir.order]
        failed,amount = source_value(self.model,point)
        require(not failed and amount==result["exit"]["objective"],"/program","original feasible cost",amount)
        if amount < 0:
            return Pending(dict(**evidence,missing="nonnegative_cost"))
        return dict(**evidence,point=point,value=amount,unit=self.ir.unit)

    def combine(self, edit, deps):
        self.work["comparisons"] += 1
        u,l = deps[edit["program"]],deps[edit["bound"]]
        require(l["scope"]=="global" and l["unit"]==u["unit"]==self.ir.unit,
                "/combine","global bound in host units",l["scope"])
        gap = residual(u["value"],l["value"],self.factor)
        pair = dict(**gap,program=edit["program"],bound=edit["bound"],point=u["point"],
                    subject=u["execution"]["subject"])
        if edit==dict(program="base",bound="initial"):
            self.seed_closed = gap["sufficient"]
        return pair if gap["sufficient"] else Pending(pair)


def search(spec, *, actions=None, budget=64, withdraw=()):
    return _search(spec, actions=actions, budget=budget, withdraw=withdraw)


def _search(spec, *, actions, budget, withdraw=(), prefix=None, reuse=True, observe=None,
            reformulate=False, phase=None):
    study = Study(spec)
    bound_rule, check_bound = "relax_and_lift", study.bound
    if reformulate:
        from functools import partial
        from .reformulation import counters
        study.work["reformulation"] = counters()
        bound_rule = "affine_relax_and_lift"
        check_bound = partial(study.bound, reformulate=True, phase=phase)
    menu = study.actions()
    supplied = actions is not None
    if not supplied:
        actions = menu
    if type(withdraw) not in (list,tuple) or any(type(v) is not str for v in withdraw):
        raise Diagnostic("E_TYPE","/withdraw","rule names",withdraw)
    if type(actions) is not list or len(actions)>128:
        raise Diagnostic("E_BUDGET","/actions","array of at most 128 edits","size")
    for action in actions:
        study.authorize(action)
    graph = Research(study.host)
    scope = dict(parent=study.parent,instance=study.ir.instance.id,reference="optimum",unit=study.ir.unit)
    registered = set()
    routes = []

    def goal(name, statement, kind):
        graph.goal(name,statement,environment=study.space.id,assumptions=study.host["model"],
                   scope=scope,allow=(kind,))

    def measured(name, check):
        def invoke(edit, deps):
            result = check(edit, deps)
            observe(name, result)
            return result
        return invoke

    def add(name, kind, edits, dependencies, rule, check, origin="host", root=False):
        if name in registered:
            return
        registered.add(name)
        if not root:
            goal(name,dict(rule=rule,edits=edits),kind)
        if prefix is not None:
            check = prefix.wrap(study, (name,kind,rule,origin,dependencies), check)
        if observe is not None:
            check = measured(name, check)
        graph.register(Proposal(name,"ratio" if root else name,kind,edits,tuple(dependencies),
                                rule,origin,1,check))

    def route(program, bound, action):
        pair = dict(program=program,bound=bound)
        name = f"route{len(routes):03}"
        routes.append(dict(name=name,action=action,**pair))
        add(name,"provide_proof",pair,[program,bound],"ratio_of_lower",study.combine,root=True)

    goal("ratio",dict(nonnegative=True,denominator=study.factor.denominator,
                      numerator=study.factor.numerator,relation="cost_le_factor_times_every_feasible_cost"),
         "provide_proof")
    add("base","change_program",{},[],"run_frozen_program",study.program)
    add("initial","provide_proof",dict(active=study.seed),[],bound_rule,check_bound)
    route("base","initial",None)
    for i,action in enumerate(actions):
        origin = "agent" if supplied else "library"
        lower_name = "initial"
        # The no-reuse control has fresh premise goals for each alternative.
        # Its program and comparison must still use the same bound within a route.
        active = list(study.seed)
        if "add" in action:
            active.append(action["add"])
            lower_name = "bound"+str(study.groups.index(action["add"]))
        if not reuse:
            lower_name = "freshLower"+str(i)
        add(lower_name,"provide_proof",dict(active=active),[],bound_rule,check_bound,origin)
        upper_name = "base"
        if action["kind"]=="provide_proof" and not reuse:
            upper_name = "freshUpper"+str(i)
            add(upper_name,"change_program",{},[],"run_frozen_program",study.program)
        elif action["kind"]!="provide_proof":
            upper_name = "candidate"+str(i)
            edit = dict(from_bound=lower_name)
            if "body" in action:
                edit["body"] = action["body"]
            add(upper_name,"change_program",edit,[lower_name],
                "agent_slot" if "body" in edit else "project_cost_and_scan",study.program,
                origin if "body" in edit else "library")
        route(upper_name,lower_name,action)
    result = graph.run("ratio",budget,withdraw)

    def evidence(key):
        return result["nodes"]["apply/"+key]

    for r in routes:
        node = evidence(r["name"])
        r.update(status=node["status"],comparison=node["evidence"],origin=(
            "host" if not r["action"] else "agent" if supplied else "library"))
    base = evidence("base")["evidence"]
    initial = evidence("initial")["evidence"]
    gap = residual(base.get("value"),initial.get("value"),study.factor)
    if study.seed_closed:
        menu = []
    for r in routes:
        candidate = evidence(r["program"])["evidence"].get("value")
        bound = evidence(r["bound"])["evidence"].get("value")
        r["saved_cost"] = base["value"]-candidate if candidate is not None and "value" in base else None
        r["raised_lower"] = bound-initial["value"] if bound is not None and "value" in initial else None
    if result["status"]=="proved":
        outcome = "sufficient_certificate"
    elif result["frontier"]:
        outcome = "budget_exhausted"
    elif "missing" in gap:
        outcome = "missing_premises"
    else:
        outcome = "open_gap"
    needs = [] if result["status"]=="proved" else gap.get("missing",["cheaper_point_or_stronger_global_lower"])
    study.work["rule_attempts"] = result["spent"]
    return dict(schema="orproof.gap-report.v1",host=study.host,parent=study.parent,allowed=menu,
                baseline=gap,routes=routes,graph=result,work=study.work,space=study.space.inspect(),
                outcome=outcome,needs=needs,graph_check="exact_finite",
                status="awaiting_lean" if result["status"]=="proved" else "open")
