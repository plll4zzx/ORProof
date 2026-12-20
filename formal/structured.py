"""Translate closed, structured scalar/vector CFGs to ORProof.Structured.

Only compiler terms and fixed backend field names enter Lean. Unused or
overlapping blocks, implicit fallthrough and non-structured edges are errors.
"""
from core.math import Diagnostic, Vector


def need(ok, location, expected):
    if not ok:
        raise Diagnostic("E_REFINEMENT", location, expected, "outside structured fragment")


def emit(procedure, inputs, layout, result, *, monitored=False):
    """Backend ABI values (field names, Lean parameters) are library constants."""
    p = procedure
    need(not (p.params or p.result or p.requires or p.ensures or p.decreases)
         and p.entry == 0 and p.blocks, "/entry", "one closed entry")
    need(len(p.layout) == len(layout), "/layout", "declared state shape")
    env = dict(inputs)
    for i, ((slot, typ, mutable), (name, expected, write)) in enumerate(zip(p.layout, layout)):
        need(slot == "@"+str(i) and typ == expected and mutable == write,
             f"/layout/{i}", "declared type and mutability")
        env[slot] = ("s."+name, typ, "s."+name+"Size" if isinstance(typ, Vector) else None)

    def ref(t):
        need(t.op == "global" and t.value in env and env[t.value][1] == t.kind and not t.args,
             t.path, "bound variable")
        return env[t.value]

    def index(t, checks, size, depth=0):
        val = expr(t, checks, depth)
        need(t.kind in ("Nat", "Int"), t.path, "integral subscript")
        if t.kind == "Int":
            checks.append(f"(0 ≤ {val})")
            val = f"(Int.toNat {val})"
        checks.append(f"({val} < {size})")
        return val

    def expr(t, checks, depth=0, signed=False):
        op, kind, args = t.op, t.kind, t.args
        need(kind in ("Int","Nat","Bool"), t.path, "scalar type")
        if signed and kind == "Nat":
            return "(Int.ofNat " + expr(t, checks, depth) + ")"
        if op == "global":
            return ref(t)[0]
        if op == "literal":
            need(type(t.value) is int and kind == "Nat" and t.value >= 0 and not args,
                 t.path, "natural literal")
            return str(t.value)
        if op == "local":
            need(kind == "Nat" and type(t.value) is int and 0 <= t.value < depth and not args,
                 t.path, "bound sum index")
            return "h"+str(depth-1-t.value)
        if op == "at":
            name, typ, size = ref(args[0])
            need(isinstance(typ, Vector) and typ.element == kind, t.path, "array element")
            return f"({name} {index(args[1], checks, size, depth)})"
        if op == "sum":
            need(kind == "Int" and args[0].kind == "Nat", t.path, "integer sum")
            bound = expr(args[0], checks, depth)
            inner = []
            value = expr(args[1], inner, depth+1, True)
            if inner:
                checks.append(f"(∀ h{depth} : Nat, h{depth} < {bound} → " + " ∧ ".join(inner) + ")")
            return f"(sumI {bound} (fun h{depth} => {value}))"
        need(op in ("+","-","*","max","<","<=","==") and len(args) == 2,
             t.path, "arithmetic or comparison")
        cast = kind == "Int" or any(a.kind == "Int" for a in args)
        x, y = [expr(a, checks, depth, cast) for a in args]
        if op == "max":
            return f"(max {x} {y})"
        symbol = {"<=":"≤","==":"="}.get(op, op)
        return f"({x} {symbol} {y})"

    def observations(term, depth=0):
        """Input reads in evaluation order, including reads made in index terms."""
        if term is None:
            return []
        if term.op == "global" and term.value in inputs:
            need(not isinstance(term.kind, Vector), term.path, "scalar input")
            return [f"[{list(inputs).index(term.value)}, -1]"]
        if term.op == "at":
            vector, pos = term.args
            reads = observations(pos, depth)
            if vector.value in inputs:
                reads.append(f"[{list(inputs).index(vector.value)}, {expr(pos, [], depth, True)}]")
            return reads
        if term.op == "sum":
            size, item = term.args
            reads = observations(size, depth)
            nested = observations(item, depth+1)
            if nested:
                reads.append(f"((List.range {expr(size, [], depth)}).flatMap "
                             f"(fun h{depth} => {' ++ '.join(nested)}))")
            return reads
        return [item for child in term.args for item in observations(child, depth)]

    def event(pc, op, args):
        fields = [str(pc)]
        variables = "s t"
        if op in ("while", "if"):
            variables = "s taken"
            fields.append("(if taken then 1 else 0)")
            if op == "while":
                variables += " measure"
                fields.append("measure")
                terms = [*args[1], args[2], args[0]]
            else:
                terms = [args[0]]
        elif op in ("let", "state"):
            terms = [args[2], args[1]]
        elif op == "update":
            terms = []
            for slot, pos, term in args:
                terms.extend((pos, term))
                # Indices use the pre-state. Observe the actual post-state field
                # instead of evaluating a duplicate of the RHS as a log value.
                field, _, size = env[slot]
                recorded = "t."+field[2:]
                if pos is not None:
                    recorded = f"({recorded} {index(pos, [], size)})"
                if term.kind == "Nat":
                    recorded = f"(Int.ofNat {recorded})"
                fields.extend((slot[1:], expr(pos, [], signed=True) if pos else "-1", recorded))
        elif op == "assert":
            terms = args
        elif op == "return":
            terms = [args[0][1]]
        else:
            terms = []
        reads = [r for t in terms for r in observations(t)]
        return "(fun "+variables+" => "+" ++ ".join(["["+", ".join(fields)+"]", *reads])+")"

    def predicate(text):
        return text + (" (fun _ => inferInstance)" if monitored else "")

    nodes, seen = {}, set()

    def sequence(start, end, top=False):
        pc, terms = start, []
        while pc != end:
            need(type(pc) is int and 0 <= pc < len(p.blocks) and pc not in seen,
                 "/block/"+str(pc), "one structured visit")
            seen.add(pc)
            b = p.blocks[pc]
            args, op = b.args, b.op
            checks, writes = [], {}
            after = b.next

            def guard():
                return predicate("(fun s => " + (" ∧ ".join(checks) or "True") + ")")

            if op in ("if", "while"):
                need(0 <= b.alternate < len(p.blocks) and pc != b.alternate, b.path, "exit edge")
                test = predicate("(fun s => " + expr(args[0], checks) + ")")
                after = b.alternate
                if op == "if":
                    # No else arm. The false successor must be the join.
                    arm = sequence(b.next, after)
                    rhs = (f"Monitor.branch {guard()} {test} {event(pc,op,args)}\n    ({arm}) Monitor.skip"
                           if monitored else f"branch {guard()} {test}\n    ({arm}) some")
                else:
                    for pred in args[1]:
                        checks.append(expr(pred, checks))
                    rank = expr(args[2], checks, signed=True)
                    body = sequence(b.next, pc)
                    rhs = (f"Monitor.loop {guard()} {test} (fun s => {rank}) {event(pc,op,args)}\n    ({body})"
                           if monitored else f"loop {guard()} {test} (fun s => {rank})\n    ({body})")
            else:
                need(b.alternate == -1, b.path, "no hidden alternative")
                if op in ("let", "state"):
                    slot, init, length = args
                    field, typ, _ = env[slot]
                    val = expr(init, checks)
                    if length is not None:
                        need(isinstance(typ, Vector) and length.kind == "Nat", b.path, "fill")
                        writes[field[2:]+"Size"] = expr(length, checks)
                        val = "(fun _ => "+val+")"
                    writes[field[2:]] = val
                elif op == "update":
                    for slot, pos, val in args:
                        target, typ, size = env[slot]
                        need(slot.startswith("@") and target[2:] not in writes, b.path, "distinct destinations")
                        value = expr(val, checks)
                        if pos is not None:
                            need(isinstance(typ, Vector), b.path, "array update")
                            addr = index(pos, checks, size)
                            value = f"(fun x => if x = {addr} then {value} else {target} x)"
                        else:
                            need(not isinstance(typ, Vector), b.path, "scalar update")
                        writes[target[2:]] = value
                elif op == "assert":
                    for pred in args:
                        checks.append(expr(pred, checks))
                elif op == "return":
                    need(top and pc == len(p.blocks)-1 and after == -1 and len(args) == 1
                         and args[0][0] == result, b.path, "final decision")
                    val, typ, size = ref(args[0][1])
                    need(typ == Vector("n","Nat"), b.path, "natural decision vector")
                    checks.append(f"({size} = n)")
                    writes["answer"] = val
                else:
                    need(op == "phase" and args in (("preprocess",),("compute",),
                         ("postprocess",),("verify",)), b.path, "pure block")
                update = ", ".join(f"{k} := {v}" for k,v in writes.items())
                action = "(fun s => { s with " + update + " })" if update else "id"
                rhs = (f"Monitor.atom {guard()} {action} {event(pc,op,args)}"
                       if monitored else f"step {guard()} {action}")
            nodes[pc] = rhs
            terms.append(f"pc{pc} n W w v")
            pc = after
        return " ;;ₛ ".join(terms) or ("Monitor.skip" if monitored else "some")

    body = sequence(0, -1, True)
    need(len(seen) == len(p.blocks) and p.blocks[-1].op == "return", "/blocks", "complete control flow")
    # Dependencies occur before their parent loop regardless of the physical block order.
    target = "Monitor.Program Frame (List Int)" if monitored else "Code Frame"
    params = "(n W : Nat) (w : Vec) (v : Values) : "+target+" :="
    return "\n\n".join([f"def pc{i} {params}\n  {rhs}" for i,rhs in nodes.items()] +
                        [f"def program {params}\n  {body}"])
