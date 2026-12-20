"""Check the local numerical premises of a finite decision search in Lean."""
from collections import Counter
from fractions import Fraction

from core.math import identity
from core.program import replay
from core.problem.domain import decision_domain
from core.revision import require
from core.search import Ledger
from formal import kernel
from formal.analysis import Encoder


def point_model(instance, enc, unit):
    """Share the exact typed point definitions with the symbolic queue path."""
    def conjunction(terms):
        return " && ".join(enc.emit(t) for t in terms) or "true"

    p = instance.problem
    assumed, required = conjunction(p.assumptions), conjunction(p.constraints)
    args = " ".join(f"x{i}" for i in range(len(enc.binders)))
    feasible = f"constraintsAt {args}"
    if p.assumptions:
        feasible = f"({assumed}) && ({feasible})"
    cost = enc.emit(p.objective)
    binders = " ".join(enc.binders)
    return ["import ORProof.Audit", "set_option maxHeartbeats 4000000",
            f"def constraintsAt {binders} : Bool := {required}",
            f"def feasible {binders} : Bool := {feasible}",
            f"def cost {binders} : Int := {cost.scaled(unit)}"]


def generate(current, execution, unit):
    instance = current.instance
    require(type(unit) is int and unit>0,"E_EXACT","/unit","positive integer",unit)
    raw = dict(execution)
    if current.projection:
        projection = raw.pop("projection",None)
    execution = replay(current.revision.program, current.analysis, instance, raw)
    if current.projection:
        expected = current.projection.validate(execution)
        require(identity("projection",projection)==identity("projection",expected),
                "E_EVIDENCE","/projection","recomputed original decision","mismatch")
    output = execution["output"]
    ledger = Ledger(instance)
    partial = output["kind"]=="partial"
    if partial or output["kind"]=="infeasible":
        require(current.analysis.contract.stop=="bounded" and execution["status"]==("partial_checked" if partial else "execution_checked"),
                "E_SCOPE","/queue","bounded search with checked exit",execution["status"])
        domain = decision_domain(instance,256)
        require(domain is not None,"E_BUDGET","/domain","at most 256 assignments","too large")
        # A dummy binder layout provides no feasibility or incumbent evidence.
        enc = Encoder(instance,next(domain[1]))
    else:
        enc = Encoder(instance,output["point"])
    lines = point_model(instance, enc, unit)
    binders = " ".join(enc.binders)
    args = " ".join(f"x{i}" for i in range(len(enc.binders)))
    names, goals = [], []
    minimize = ledger.minimize

    def witness(point):
        return " ".join(Encoder(instance, point).witness)

    def region(r):
        tests = []
        for i, ((lo, hi), base) in enumerate(zip(r.box, ledger.root.box)):
            if (lo,hi) != base:
                tests.append(f"(x{i}.val = {lo-base[0]})")
                require(lo==hi, "E_REGION", "/box", "fixed or unchanged coordinate", i)
        return " ∧ ".join(tests) or "True"

    def bound(r):
        require(ledger.point is not None, "E_EVIDENCE", "/incumbent", "verified point", None)
        v = Fraction(r.dual)*unit
        def scaled(arg):
            return f"({v.denominator} * (cost {arg}))"
        cut = f"({v.numerator} : Int)"
        incumbent = witness(ledger.point)
        lower, upper = (scaled(incumbent),scaled(args)) if minimize else (scaled(args),scaled(incumbent))
        return (f"feasible {incumbent} = true ∧ "
                + every(r, f"{lower} ≤ {cut} ∧ {cut} ≤ {upper}"))

    def every(r, conclusion):
        prefix = f"∀ {binders}, " if binders else ""
        return f"({prefix}feasible {args} = true → ({region(r)}) → ({conclusion}))"

    def prove(op, r, statement):
        name = f"regionCheck{len(names)}"
        names.append(name)
        goals.append(dict(theorem=name, op=op, region=r.id, statement=statement))
        lines.append(f"theorem {name} : {statement} := by decide +kernel")

    events = output["certificate"]["events"]
    trace = [event for event in execution["trace"] if "rule" in event]
    require(len(trace)==len(events)<=1024, "E_BUDGET", "/events", "at most 1024 aligned rules",len(events))
    for i, (item, step) in enumerate(zip(events,trace)):
        op, key = item["op"], item["region"]
        r = ledger.pending[key]
        before = ledger.rank
        if op=="prune":
            claim = bound(r)
        elif op=="exclude":
            claim = every(r, "False")
        elif op=="visit":
            point = witness(item["point"])
            value = Fraction(r.dual)*unit
            require(value.denominator==1,"E_EXACT","/visit","integral scaled cost",str(value))
            claim = f"feasible {point} = {str(item['feasible']).lower()} ∧ cost {point} = ({value.numerator})"
            claim += " ∧ "+every(r, f"feasible {point} = true ∧ cost {args} = cost {point}")
            require(all(lo==hi for lo,hi in r.box), "E_REGION", "/visit", "singleton", key)
        else:
            require(op=="split","E_RULE","/events","split, visit, exclude or prune",op)
            lo, hi = r.box[item["axis"]]
            width = hi-lo+1
            values = ", ".join(str(v) for v in item["values"])
            claim = (f"([{values}] : List Int).length = {width} ∧ "
                     f"(∀ i : Fin {width}, (({lo} : Int) + i.val) ∈ ([{values}] : List Int))")
        ledger.transition(key,op,axis=item.get("axis"),values=item.get("values"))
        require((step["rule"],step["region"],step["op"],step["rank"],step["pending"])==
                (i,key,op,ledger.rank,len(ledger.pending)), "E_EVIDENCE", "/trace", "matching rule and rank", i)
        claim += f" ∧ ({ledger.rank} : Nat) < {before}"
        prove(op,r,claim)
    for r in ledger.pending.values():
        if partial:
            v = Fraction(r.dual)*unit
            term = f"({v.denominator} * (cost {args}))"
            cut = f"({v.numerator} : Int)"
            prove("pending",r,every(r,f"{cut} ≤ {term}" if minimize else f"{term} ≤ {cut}"))
        else:
            prove("finish",r,bound(r))
    require(identity("exit",ledger.output("suspend" if partial else "finish"))==identity("exit",output),
            "E_EVIDENCE","/output","matching frontier and witness","mismatch")
    lines.extend("run_cmd ORProof.audit `"+name for name in names)
    return "\n".join(lines)+"\n", names, goals


def check(current,execution,unit):
    code, names, goals = generate(current,execution,unit)
    status, axioms, log = kernel.audited_module(kernel.ROOT,code,names)
    require(status=="accepted" and set(axioms)==set(names), "E_KERNEL","/frontier",
            "verified instance region premises", [status,log[-800:]])
    return dict(status="proved", scope="instance_region_premises", family="open", unit=unit,
                subject=current.revision.program.bind(current.analysis).id, revision=current.id,
                events=identity("box-events.v1",execution["output"]["certificate"]["events"]),
                counts=dict(Counter(g["op"] for g in goals)), goals=goals, axioms=axioms,
                module=kernel.digest(code), translation="trusted_box_and_term_encoding")
